// Enumerate greedy square terms with no square sum of two or more positions.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
constexpr Integer low_limit = 1'500'000;

Integer floor_root(Integer n) {
    Integer r = static_cast<Integer>(std::sqrt(static_cast<double>(n)));
    // All arguments are <= 2^62; the corrections use exact products.
    while ((r+1)*(r+1) <= n) ++r;
    while (r*r > n) --r;
    return r;
}

class SubsetSums {
    std::vector<unsigned char> low{1};
    std::vector<Integer> shifts{0};
public:
    explicit SubsetSums(const std::vector<Integer>& prefix) {
        for (Integer term : prefix) {
            if (low.size()-1+term <= low_limit) {
                std::size_t old = low.size();
                low.resize(old+term);
                for (std::size_t j = old; j-- > 0;) {
                    low[j+term] |= low[j];
                }
            } else {
                if (shifts.size() >= (1u << 23)) throw std::runtime_error("High part exceeds configured memory budget");
                std::size_t old = shifts.size();
                shifts.resize(2*old);
                for (std::size_t j=0; j<old; ++j) shifts[old+j] = shifts[j]+term;
            }
        }
        std::sort(shifts.begin(), shifts.end());
        shifts.erase(std::unique(shifts.begin(),shifts.end()),shifts.end());
    }

    // Find t>q with t^2-q^2 a subset sum. The strict inequality excludes the
    // empty subset because every term in the prefix is positive.
    Integer conflict(Integer q) const {
        const Integer square = q*q;
        for (Integer shift : shifts) {
            const Integer lower = square+shift, upper=lower+low.size()-1;
            Integer t=floor_root(lower);
            if (t*t<lower || t==q) ++t;
            for (Integer val=t*t; val<=upper; val+=2*t+1,++t) {
                if (low[val-lower]) return t;
            }
        }
        return 0;
    }
};

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) {
        std::cerr << "Usage: squares_search NUMBER_OF_TERMS MAX_ROOT [REJECTION_CERTIFICATE]\n";
        return 2;
    }
    int count=std::stoi(argv[1]);
    Integer max_root=std::stoull(argv[2]);
    if (count<1 || max_root>1'000'000'000ULL) throw std::invalid_argument("Unsupported limits");
    std::ofstream certificate;
    if (argc==4) {
        if (std::filesystem::exists(argv[3])) throw std::runtime_error("Certificate destination exists");
        certificate.open(argv[3], std::ios::binary);
        certificate.exceptions(std::ios::failbit | std::ios::badbit);
    }
    auto record = [&](Integer delta) {
        if (!certificate.is_open()) return;
        if (delta > UINT32_MAX) throw std::overflow_error("Square difference does not fit the certificate");
        unsigned char bytes[4];
        for (int j=0; j<4; ++j) bytes[j] = static_cast<unsigned char>(delta >> (8*j));
        certificate.write(reinterpret_cast<const char*>(bytes),4);
    };
    std::vector<Integer> terms;
    Integer q=1, sum=0;
    for (int i=1; i<=count; ++i) {
        if (sum > (Integer{1}<<62)-max_root*max_root) throw std::overflow_error("Square root input range exceeded");
        SubsetSums previous(terms);
        Integer first=q, hash=14695981039346656037ULL;
        for (; q<=max_root; ++q) {
            Integer t=previous.conflict(q);
            if (!t) break;
            record(t-q);
            // Deterministic fingerprint of one certified rejection for every
            // candidate root in [first,q). Arithmetic is modulo 2^64.
            hash ^= t;
            hash *= 1099511628211ULL;
        }
        if (q>max_root) {
            std::cout << "next_root_gt " << max_root << " index " << i << std::endl;
            return 0;
        }
        Integer term=q*q;
        record(0);
        terms.push_back(term);sum+=term;
        std::cout << i << ' ' << q << ' ' << term << ' ' << first << ' ' << q-first
                  << ' ' << std::hex << hash << std::dec << std::endl;
    }
}
