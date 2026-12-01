// Exhaustive search of x^3+1=(x-k)y^3 with k positive in a specified interval.
// GCC/Clang are required for the unsigned 128-bit integer type.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
using wide = unsigned __int128;

struct PrimeRoots {
    unsigned p, first, second;
};
struct Power {
    u64 prime;
    unsigned exponent;
};

u64 power_mod(u64 base, unsigned exponent, unsigned p) {
    u64 result = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) result = result * base % p;
        base = base * base % p;
        exponent /= 2;
    }
    return result;
}

std::vector<unsigned> smallest_factors(unsigned limit) {
    std::vector<unsigned> spf(limit+1);
    for (unsigned p = 2; p <= limit; ++p) {
        if (spf[p] != 0) continue;
        spf[p] = p;
        if (p > limit/p) continue;
        for (unsigned j = p*p; j <= limit; j += p) {
            if (spf[j] == 0) spf[j] = p;
        }
    }
    return spf;
}

std::vector<PrimeRoots> sieve_roots(const std::vector<unsigned>& spf) {
    // x^2-x+1 vanishes at 2 modulo 3, and for p=1 mod 3 at the
    // negatives of the two primitive third roots of unity modulo p.
    std::vector<PrimeRoots> roots{{3,2,2}};
    for (unsigned p = 7; p < spf.size(); p += 6) {
        if (spf[p] != p) continue;
        u64 w = 1;
        for (unsigned a = 2; w == 1; ++a) w = power_mod(a,(p-1)/3,p);
        roots.push_back({p,unsigned(p-w),unsigned((1+w)%p)});
    }
    return roots;
}

void append_factor(std::vector<Power>& factors, u64 p, unsigned exponent) {
    for (Power& f : factors) {
        if (f.prime == p) { f.exponent += exponent; return; }
    }
    factors.push_back({p,exponent});
}

std::vector<wide> make_divisors(const std::vector<Power>& factors, wide expected) {
    std::vector<wide> result{1};
    wide product = 1;
    for (const Power& f : factors) {
        const std::size_t old_size = result.size();
        wide power = 1;
        for (unsigned e = 1; e <= f.exponent; ++e) {
            power *= f.prime;
            product *= f.prime;
            for (std::size_t j = 0; j < old_size; ++j) result.push_back(result[j]*power);
        }
    }
    if (product != expected) throw std::runtime_error("factorization mismatch");
    return result;
}

constexpr unsigned modulus = 7*9*13*19*31;
std::vector<bool> cube_residues() {
    std::vector<bool> residues(modulus);
    for (u64 r = 0; r < modulus; ++r) residues[(r*r%modulus)*r%modulus] = true;
    return residues;
}

mpz_class as_integer(wide value) {
    mpz_class z;
    mpz_import(z.get_mpz_t(),1,1,sizeof(value),0,0,&value);
    return z;
}

int main(int argc,char** argv) {
    if (argc != 3) { std::cerr << "Usage: search FIRST_K LAST_K\n"; return 2; }
    unsigned low = 0, high = 0;
    auto read_bound = [](const char* input, unsigned& bound) {
        const std::string s(input);
        const auto [end, error] = std::from_chars(s.data(),s.data()+s.size(),bound);
        return error == std::errc{} && end == s.data()+s.size();
    };
    if (!read_bound(argv[1],low) || !read_bound(argv[2],high)) return 2;
    // k² fits u64 and k³+1 fits wide. The final cube test uses GMP.
    if (low < 1 || low > high || high > 100000000) return 2;
    const auto spf = smallest_factors(high+1);
    const auto roots = sieve_roots(spf);
    const auto residues = cube_residues();
    u64 candidates = 0, survivors = 0, solutions = 0;
    const unsigned block_size = 32768;
    for (unsigned lo = low; lo <= high; lo += block_size) {
        const unsigned hi = std::min(high,lo+block_size-1), size = hi-lo+1;
        std::vector<u64> remaining(size);
        std::vector<std::vector<Power>> factors(size);
        for (unsigned i = 0; i < size; ++i) {
            const u64 k = lo+i;
            remaining[i] = k*k-k+1;
            unsigned h = k+1;
            while (h > 1) {
                const unsigned p = spf[h];
                unsigned e = 0;
                do { h /= p; ++e; } while (h % p == 0);
                append_factor(factors[i],p,e);
            }
        }
        for (const PrimeRoots& pr : roots) {
            if (pr.p > hi) break;
            auto strip = [&](unsigned r) {
                for (unsigned i = (r+pr.p-lo%pr.p)%pr.p; i < size; i += pr.p) {
                    unsigned e = 0;
                    do { remaining[i] /= pr.p; ++e; } while (remaining[i] % pr.p == 0);
                    append_factor(factors[i],pr.p,e);
                }
            };
            strip(pr.first);
            if (pr.second != pr.first) strip(pr.second);
        }
        for (unsigned i = 0; i < size; ++i) {
            const u64 k = lo+i;
            const wide c = wide(k)*k*k+1;
            if (remaining[i] > 1) append_factor(factors[i],remaining[i],1);
            // Any composite remainder would have a prime factor <= sqrt(k^2-k+1) <= hi.
            for (const wide d : make_divisors(factors[i],c)) {
                ++candidates;
                const wide e = c/d;
                const u64 dr=d%modulus, kr=k%modulus;
                const u64 rem=(dr*dr+3*kr*dr+3*kr*kr+u64(e%modulus))%modulus;
                if (!residues[rem]) continue;
                ++survivors;
                const mpz_class D=as_integer(d), K=as_integer(k);
                const mpz_class v=D*D+3*K*D+3*K*K+as_integer(e);
                mpz_class y;
                if (mpz_root(y.get_mpz_t(),v.get_mpz_t(),3)) {
                    ++solutions;
                    std::cout << "solution k="<<k<<" d="<<D<<" x="<<(K+D)<<" y="<<y<<"\n";
                }
            }
        }
    }
    std::cout << "first_k="<<low<<" last_k="<<high<<" k_count="<<(high-low+1)
              <<" divisors="<<candidates<<" cube_residue_survivors="<<survivors
              <<" solutions="<<solutions<<"\n";
}
