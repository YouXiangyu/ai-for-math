#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

// Group equal-length inputs by their entire prefix of product digit sums.
// Splitting the groups partitions the actual pairs, without hashing any signatures.
using Group = std::vector<unsigned>;
std::array<unsigned,10000> small_sum{};
unsigned digitsum(std::uint64_t x) {
    unsigned sum = 0;
    while (x) { sum += small_sum[x % 10000]; x /= 10000; }
    return sum;
}
std::uint64_t pairs(std::uint64_t count) { return count*(count-1)/2; }

void check(unsigned lo, unsigned hi) {
    std::map<unsigned,Group> initial;
    for (unsigned x=lo; x<=hi; ++x)
        if (x%10) initial[digitsum(x)].push_back(x);
    std::vector<Group> groups;
    std::uint64_t total=0, separated=0, last_count=0;
    for (auto& [signature,values] : initial)
        if (values.size()>=2) { total+=pairs(values.size()); groups.push_back(std::move(values)); }
    unsigned n=1, savedA=0, savedB=0;
    unsigned previous=0, previous_a=0, previous_b=0, current=0, current_a=0, current_b=0;
    while (!groups.empty()) {
        ++n;
        last_count=0;
        std::vector<Group> next;
        next.reserve(groups.size());
        for (auto& values : groups) {
            // Initial groups and all of their buckets preserve ascending order.
            if (n>=values[1]) {
                std::cerr << "No earlier witness: " << values[0] << " " << values[1] << "\n";
                std::exit(2);
            }
            const unsigned first=digitsum(std::uint64_t(n)*values[0]);
            auto different=std::find_if(values.begin()+1,values.end(),[&](unsigned x) {
                return digitsum(std::uint64_t(n)*x)!=first;
            });
            if (different==values.end()) { next.push_back(std::move(values)); continue; }
            savedA=values[0]; savedB=*different;
            last_count+=pairs(values.size());
            if (values.size()==2) continue;
            std::map<unsigned,Group> buckets;
            for (unsigned x : values) buckets[digitsum(std::uint64_t(n)*x)].push_back(x);
            for (auto& [signature,bucket] : buckets)
                if (bucket.size()>=2) {
                    last_count-=pairs(bucket.size());
                    next.push_back(std::move(bucket));
                }
        }
        if (last_count) { previous=current; previous_a=current_a; previous_b=current_b; current=n; current_a=savedA; current_b=savedB; }
        separated+=last_count;
        groups.swap(next);
    }
    if (separated!=total) std::exit(3);
    std::cout << lo << ',' << hi << ',' << total << ',' << separated << ','
              << (total?n:0) << ',' << last_count << ',' << savedA << ',' << savedB << ',' << previous << ',' << previous_a << ',' << previous_b << '\n';
}
int main(int argc,char** argv) {
    if (argc!=2) return 1;
    const unsigned hi=std::stoul(argv[1]);
    if (hi<1 || hi>9999999) return 1;
    for (unsigned i=1;i<10000;++i) small_sum[i]=small_sum[i/10]+i%10;
    std::cout << "min_input,max_input,eligible_pairs,separated_pairs,max_least_multiplier,pairs_at_maximum,example_a,example_b,second_largest,second_example_a,second_example_b\n";
    for (unsigned lo=1;lo<=hi;lo*=10) check(lo,std::min(hi,10*lo-1));
}
