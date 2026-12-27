// Memoization of equivalence queries, independent of the solver behind them.
//
// Both Z3Verifier.cpp and BitwuzlaVerify.cpp include this: the two are
// alternative implementations of the same entry points, and the cache key does
// not depend on which solver discharges the query.
#pragma once

#include "cobra/core/Expr.h"
#include "cobra/verify/Z3Verifier.h"

#include <cstddef>
#include <cstdint>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace cobra::verify_detail {

    inline uint64_t CacheWidthMask(uint32_t bitwidth) {
        return bitwidth >= 64 ? ~uint64_t{ 0 } : ((uint64_t{ 1 } << bitwidth) - 1);
    }

    // 128-bit non-cryptographic structural hash formatted as 22 Base64 chars,
    // fitting inside libc++ SSO (zero heap allocations per cache lookup).
    struct VerifyHash128
    {
        uint64_t lo = 0xCBF29CE484222325ULL;
        uint64_t hi = 0x9E3779B97F4A7C15ULL;

        void Mix(uint64_t value) {
            lo ^= value;
            lo *= 0x100000001B3ULL;
            hi ^= value + 0x9E3779B97F4A7C15ULL + (hi << 6) + (hi >> 2);
            hi *= 0xBF58476D1CE4E5B9ULL;
            hi ^= hi >> 31;
        }

        void MixBytes(std::string_view sv) {
            Mix(static_cast< uint64_t >(sv.size()));
            uint64_t chunk = 0;
            unsigned shift = 0;
            for (const char ch : sv) {
                chunk |= static_cast< uint64_t >(static_cast< unsigned char >(ch)) << shift;
                shift += 8;
                if (shift == 64) {
                    Mix(chunk);
                    chunk = 0;
                    shift = 0;
                }
            }
            if (shift != 0) {
                Mix(chunk);
            }
        }

        std::string Encode() const {
            static constexpr char kAlpha[65] =
                "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
            std::string out(22, 'A');
            uint64_t a = lo;
            uint64_t b = hi;
            for (size_t i = 0; i < 11; ++i) {
                out[i]      = kAlpha[a & 63U];
                a >>= 6;
                out[11 + i] = kAlpha[b & 63U];
                b >>= 6;
            }
            return out;
        }
    };

    // Post-order structural hash of the tree. Constants are masked to `bitwidth` so two
    // semantically identical constants (`-1` vs `0xFFFFFFFF` at 32-bit) share one key.
    inline void HashExpr(VerifyHash128 &h, const Expr &expr, uint32_t bitwidth = 64) {
        h.Mix(0x100ULL + static_cast< uint64_t >(expr.kind));
        switch (expr.kind) {
            case Expr::Kind::kConstant:
                h.Mix(expr.constant_val & CacheWidthMask(bitwidth));
                break;
            case Expr::Kind::kShr:
                h.Mix(expr.constant_val);
                break;
            case Expr::Kind::kVariable:
                h.Mix(expr.var_index);
                break;
            default:
                break;
        }
        h.Mix(static_cast< uint64_t >(expr.children.size()));
        for (const auto &child : expr.children) {
            HashExpr(h, *child, bitwidth);
        }
        h.Mix(0xFF00ULL + static_cast< uint64_t >(expr.kind));
    }

    inline void HashSettings(
        VerifyHash128 &h, uint32_t bitwidth, const std::vector< std::string > &var_names,
        const Z3VerificationSettings &settings
    ) {
        h.Mix(0x5E771465ULL);
        h.Mix(bitwidth);
        h.Mix(settings.timeout_ms);
        h.Mix(static_cast< uint64_t >(settings.unknown_result_mode));
        h.Mix(settings.rewrite_level);
        h.Mix(static_cast< uint64_t >(settings.constant_products));
        h.Mix(static_cast< uint64_t >(var_names.size()));
    }

    // Definite-answer key: mathematically independent of timeout, solver strategy,
    // rewrite level, constant product encoding, and unknown-result policy.
    inline std::string DefiniteExprQueryKey(
        const Expr &original, const Expr &simplified,
        size_t num_vars, uint32_t bitwidth
    ) {
        VerifyHash128 h;
        h.Mix(0x44454645ULL);
        HashExpr(h, original, bitwidth);
        h.Mix(0x3D3D3D3DULL);
        HashExpr(h, simplified, bitwidth);
        h.Mix(bitwidth);
        h.Mix(static_cast< uint64_t >(num_vars));
        return h.Encode();
    }

    inline std::string DefiniteCoeffQueryKey(
        const std::vector< uint64_t > &cob_coeffs, const Expr &simplified,
        uint32_t num_vars, uint32_t bitwidth
    ) {
        const uint64_t mask = CacheWidthMask(bitwidth);
        VerifyHash128 h;
        h.Mix(0x44454643ULL);
        h.Mix(num_vars);
        h.Mix(static_cast< uint64_t >(cob_coeffs.size()));
        for (uint64_t coeff : cob_coeffs) {
            h.Mix(coeff & mask);
        }
        h.Mix(0x3D3D3D3DULL);
        HashExpr(h, simplified, bitwidth);
        h.Mix(bitwidth);
        return h.Encode();
    }

    inline std::string ExprQueryKey(
        const Expr &original, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t bitwidth,
        const Z3VerificationSettings &settings
    ) {
        VerifyHash128 h;
        h.Mix(0x45585052ULL);
        HashExpr(h, original, bitwidth);
        h.Mix(0x3D3D3D3DULL);
        HashExpr(h, simplified, bitwidth);
        HashSettings(h, bitwidth, var_names, settings);
        return h.Encode();
    }

    // The key of a question asked through `VerifyExprsWithStrategy`: a definite
    // answer is the same whoever gave it, but whether a question comes back
    // unknown depends on how it was asked as well.
    inline std::string StrategyQueryKey(
        const Expr &original, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t bitwidth,
        const Z3VerificationSettings &settings
    ) {
        VerifyHash128 h;
        h.Mix(0x53545241ULL);
        HashExpr(h, original, bitwidth);
        h.Mix(0x3D3D3D3DULL);
        HashExpr(h, simplified, bitwidth);
        HashSettings(h, bitwidth, var_names, settings);
        h.Mix(static_cast< uint64_t >(settings.strategy));
        h.Mix(settings.sweep ? 1ULL : 0ULL);
        h.MixBytes(settings.llvm_passes);
        return h.Encode();
    }

    inline std::string CoeffQueryKey(
        const std::vector< uint64_t > &cob_coeffs, const Expr &simplified,
        const std::vector< std::string > &var_names, uint32_t num_vars, uint32_t bitwidth,
        const Z3VerificationSettings &settings
    ) {
        const uint64_t mask = CacheWidthMask(bitwidth);
        VerifyHash128 h;
        h.Mix(0x434F4546ULL);
        h.Mix(num_vars);
        h.Mix(static_cast< uint64_t >(cob_coeffs.size()));
        for (uint64_t coeff : cob_coeffs) {
            h.Mix(coeff & mask);
        }
        h.Mix(0x3D3D3D3DULL);
        HashExpr(h, simplified, bitwidth);
        HashSettings(h, bitwidth, var_names, settings);
        return h.Encode();
    }

    // Answers keyed by definite semantic key (timeout/strategy-independent) for
    // proved/refuted answers and by full query key for unknowns.
    class QueryCache
    {
      public:
        std::optional< Z3VerifyResult > Find(
            const std::string &definite_key, const std::string &full_key,
            Z3UnknownResultMode unknown_mode
        ) const {
            const std::shared_lock< std::shared_mutex > lock(mutex_);
            if (const auto kEntry = entries_.find(definite_key); kEntry != entries_.end()) {
                return kEntry->second;
            }
            if (const auto kPrev = prev_entries_.find(definite_key); kPrev != prev_entries_.end()) {
                return kPrev->second;
            }
            const auto kUnknown = unknowns_.find(full_key);
            if (kUnknown == unknowns_.end()) {
                return std::nullopt;
            }
            Z3VerifyResult result = kUnknown->second;
            result.equivalent     = unknown_mode == Z3UnknownResultMode::kTreatAsEquivalent;
            return result;
        }

        std::optional< Z3VerifyResult >
        Find(const std::string &key, Z3UnknownResultMode unknown_mode) const {
            return Find(key, key, unknown_mode);
        }

        std::vector< std::pair< std::string, Z3VerifyResult > > Unknowns() const {
            const std::shared_lock< std::shared_mutex > lock(mutex_);
            return { unknowns_.begin(), unknowns_.end() };
        }

        Z3VerifyResult
        Insert(std::string definite_key, std::string full_key, const Z3VerifyResult &result) {
            const std::unique_lock< std::shared_mutex > lock(mutex_);
            if (result.unknown) {
                if (unknowns_.size() >= kMaxUnknowns) {
                    unknowns_.clear();
                    unknowns_by_def_.clear();
                }
                auto [it, inserted] = unknowns_.emplace(full_key, result);
                if (inserted) {
                    unknowns_by_def_[definite_key].push_back(std::move(full_key));
                }
                return it->second;
            }
            unknowns_.erase(full_key);
            if (const auto uit = unknowns_by_def_.find(definite_key); uit != unknowns_by_def_.end()) {
                for (const auto &ukey : uit->second) {
                    unknowns_.erase(ukey);
                }
                unknowns_by_def_.erase(uit);
            }
            if (entries_.size() >= kMaxEntries) {
                prev_entries_ = std::move(entries_);
                entries_.clear();
            }
            return entries_.emplace(std::move(definite_key), result).first->second;
        }

        Z3VerifyResult Insert(std::string key, const Z3VerifyResult &result) {
            std::string full_copy = key;
            return Insert(std::move(key), std::move(full_copy), result);
        }

      private:
        static constexpr size_t kMaxEntries  = size_t{ 1 } << 16;
        static constexpr size_t kMaxUnknowns = size_t{ 1 } << 18;
        mutable std::shared_mutex mutex_;
        std::unordered_map< std::string, Z3VerifyResult > entries_;
        std::unordered_map< std::string, Z3VerifyResult > prev_entries_;
        std::unordered_map< std::string, Z3VerifyResult > unknowns_;
        std::unordered_map< std::string, std::vector< std::string > > unknowns_by_def_;
    };

    inline QueryCache &Cache() {
        static QueryCache cache;
        return cache;
    }

} // namespace cobra::verify_detail
