#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using U64 = std::uint64_t;
using U128 = unsigned __int128;

template<class T>
static bool parse_unsigned(const char* input, T& value) {
    const std::string s(input);
    const auto [end,error]=std::from_chars(s.data(),s.data()+s.size(),value);
    return !s.empty() && error==std::errc{} && end==s.data()+s.size();
}

static bool adjacent_equal(const std::string& s) {
    return std::adjacent_find(s.begin(), s.end()) != s.end();
}

static mpz_class big(U64 x) {
    mpz_class a;
    mpz_import(a.get_mpz_t(), 1, 1, sizeof(x), 0, 0, &x);
    return a;
}

static bool proved_prefix(U64 a, unsigned bound) {
    mpz_class left_base = big(a), right_base = left_base+1, left=1, right=1;
    for (unsigned k=1; k<=bound; ++k) {
        left *= left_base; right *= right_base;
        const auto lo=left.get_str();
        const mpz_class upper=right-1;
        const auto hi=upper.get_str();
        if (lo.size()!=hi.size()) continue;
        for (std::size_t i=0; i<lo.size() && lo[i]==hi[i]; ++i) {
            if (i && lo[i]==lo[i-1]) return true;
        }
    }
    return false;
}

static unsigned first_hit(U64 a, unsigned bound) {
    mpz_class base=big(a), power=1;
    for (unsigned k=1; k<=bound; ++k) {
        power*=base;
        if (adjacent_equal(power.get_str())) return k;
    }
    return 0;
}

struct Audit {
    unsigned bound;
    U64 tested=0, no_hit=0;
    std::array<U64, 23> witnesses{};
    void check(U64 a) {
        if (a<2) return;
        ++tested;
        const unsigned k=first_hit(a,bound);
        ++witnesses[k];
        if(!k) {
            ++no_hit;
            std::cout << "NO_HIT " << a << '\n';
        }
    }
};

static std::vector<U64> prefixes(unsigned digits, Audit& audit) {
    std::vector<U64> cur;
    for (U64 i=1; i<10; ++i) cur.push_back(i);
    for (unsigned d=1; d<=digits; ++d) {
        std::vector<U64> survivors;
        for (U64 p:cur) {
            if(proved_prefix(p,audit.bound)) continue;
            audit.check(p);
            if(d==digits) survivors.push_back(p);
            else for(U64 j=0;j<10;++j) survivors.push_back(10*p+j);
        }
        auto count=d==digits?survivors.size():survivors.size()/10;
        std::cout << "prefix " << d << " examined " << cur.size()
                  << " uncut " << count << std::endl;
        cur.swap(survivors);
    }
    return cur;
}

static std::vector<U64> suffixes(unsigned digits, unsigned bound) {
    std::vector<U64> cur;
    for (U64 i=0;i<10;++i) cur.push_back(i);
    U64 place=10;
    for(unsigned d=2;d<=digits;++d, place*=10) {
        const U64 modulus=10*place;
        std::vector<U64> survivors;
        for(U64 suffix:cur) for(U64 j=0;j<10;++j) {
            const U64 value=suffix+j*place;
            U64 residue=1;
            bool cut=false;
            for(unsigned k=1;k<=bound;++k) {
                residue=U64(U128(residue)*value%modulus);
                if(residue/place==residue/(place/10)%10) {cut=true;break;}
            }
            if(!cut) survivors.push_back(value);
        }
        std::cout << "suffix " << d << " examined " << 10*cur.size()
                  << " uncut " << survivors.size() << std::endl;
        cur.swap(survivors);
    }
    std::sort(cur.begin(),cur.end());
    return cur;
}

static U64 ten(unsigned n) {
    U64 result=1;
    for(unsigned i=0;i<n;++i) result*=10;
    return result;
}

static void join_layer(const std::vector<U64>& prefix, const std::vector<U64>& suffix,
                       unsigned pd, unsigned sd, unsigned length, U64 maximum, Audit& audit) {
    const unsigned tail=length-pd;
    const U64 shift=ten(tail), overlap=ten(sd-tail), old=audit.tested;
    for(U64 p:prefix) {
        const U128 base=U128(p)*shift;
        if(base>maximum) break; // prefix list is sorted
        const U64 lo=p%overlap*shift;
        const auto first=std::lower_bound(suffix.begin(),suffix.end(),lo);
        const auto end=std::lower_bound(first,suffix.end(),lo+shift);
        for(auto it=first;it!=end;++it) {
            U128 candidate=base+(*it-lo);
            if(candidate>maximum) break;
            audit.check(U64(candidate));
        }
    }
    std::cout << "length " << length << " joined " << audit.tested-old
              << " cumulative_no_hit " << audit.no_hit << std::endl;
}

int main(int argc,char** argv) {
    if(argc!=5) {
        std::cerr << "Usage: program EXPONENT PREFIX_DIGITS SUFFIX_DIGITS LARGEST_BASE\n";return 2;
    }
    unsigned k=0, pd=0, sd=0;
    U64 maximum=0;
    if(!parse_unsigned(argv[1],k) || !parse_unsigned(argv[2],pd) ||
       !parse_unsigned(argv[3],sd) || !parse_unsigned(argv[4],maximum)) return 2;
    const auto started=std::chrono::steady_clock::now();
    const unsigned len=unsigned(std::to_string(maximum).size());
    if(k<1||k>22||pd<1||pd>16||sd<2||sd>13||pd<sd||len<pd+1||len>pd+sd) return 2;
    Audit audit{k};
    const auto p=prefixes(pd,audit);
    const auto s=suffixes(sd,k);
    for(unsigned d=pd+1;d<=len;++d) join_layer(p,s,pd,sd,d,maximum,audit);
    std::cout << "bound " << k << " maximum " << maximum << " exact_checks " << audit.tested
              << " no_hit " << audit.no_hit << "\nhits among explicit checks";
    for(unsigned i=1;i<=k;++i) std::cout << ' ' << i << ':' << audit.witnesses[i];
    const auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-started);
    std::cout << '\n' << "elapsed_seconds " << elapsed.count() << '\n';
}
