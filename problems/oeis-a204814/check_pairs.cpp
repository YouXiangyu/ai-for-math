// A204814 certificate search. Compile with a C++17 compiler supporting uint128.
// Sondow's Theorem 2 (https://arxiv.org/abs/0907.5232) gives R_k < 4k log(4k).
// A205301 records the earlier computation through 25 million indices.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) { std::cerr << "supply the positive maximum index\n"; return 2; }
    const long long requested = std::atoll(argv[1]);
    if (requested < 10000 || requested > 100000000) return 2;
    const int N = static_cast<int>(requested), limit = 4*N, bound = 2*N;
    std::vector<bool> composite(limit/2+1), ramanujan(bound/2+1);
    auto prime = [&](int x) { return x == 2 || (x >= 3 && (x & 1) && !composite[x/2]); };
    for (int p=3; 1LL*p*p <= limit; p+=2) {
        if (!prime(p)) continue;
        for (int k=p*p; k<=limit; k+=2*p) composite[k/2]=true;
    }
    int difference = 0, max_rank = 1;
    auto increment = [&](int x) { return int(prime(x)) - int((x%2 == 0) && prime(x/2)); };
    for (int x=1; x<=limit; ++x) {
        difference += increment(x);
        if (x<bound) max_rank = std::max(max_rank,1+difference);
    }
    // exp(1)>8/3 by its first four Taylor terms. An integer L satisfying
    // 4*max_rank < (8/3)^L therefore gives log(4*max_rank)<L.
    unsigned __int128 e_num=1,e_den=1; int L=0;
    while (e_num <= static_cast<unsigned __int128>(4*max_rank)*e_den) {
        e_num*=8; e_den*=3; ++L;
    }
    const long long rank_cutoff=4LL*max_rank*L;
    if(rank_cutoff >= limit) { std::cerr<<"insufficient sieve limit\n";return 3; }
    int suffix_min=difference;
    bool two_is_ramanujan=false;
    for (int x=limit; x>=1; --x) {
        int prev = difference-increment(x);
        if (x<=bound && prev<suffix_min) {
            if (!prime(x)) { std::cerr<<"nonprime suffix jump\n";return 4; }
            if (x==2) two_is_ramanujan=true;
            else ramanujan[x/2]=true;
        }
        difference=prev;
        suffix_min=std::min(suffix_min,prev);
    }
    if(difference!=0 || !two_is_ramanujan) return 5;
    std::vector<int> primes{2};
    for (int p=3;p<=bound;p+=2) if (ramanujan[p/2]) primes.push_back(p);
    auto is_ramanujan = [&](int x) {return x==2 || ((x&1) && ramanujan[x/2]);};
    std::cout<<"rank upper "<<max_rank<<" log upper "<<L<<" tail cutoff "<<rank_cutoff
             <<" sieve limit "<<limit<<" Ramanujan primes <= "<<bound<<": "<<primes.size()<<'\n';
    int zeros=0, last_zero=0, largest_small=0, largest_small_at=0;
    uint64_t hash=14695981039346656037ULL;
    // FNV-1a over the four little-endian bytes of each smallest witness (0 for
    // an exception), in index order starting with n=1; reproducibility checksum.
    for (int n=1;n<=N;++n) {
        int first=0;
        for(int p:primes) {
            if(p>n) break;
            int q=2*n-p;
            if(is_ramanujan(q)) {first=p;break;}
        }
        if(!first){++zeros;last_zero=n;}
        else if (first>largest_small){largest_small=first;largest_small_at=n;}
        for(int shift=0;shift<32;shift+=8) {hash^=uint64_t((first>>shift)&255);hash*=1099511628211ULL;}
        if(n%1000000==0 || n==N) {
            std::cout<<"n "<<n<<" represented "<<n-zeros<<" zeros "<<zeros<<" largest_zero "<<last_zero
                     <<" largest_first "<<largest_small<<" at "<<largest_small_at<<" last_pair "<<first<<'+'<<(first?2*n-first:0)
                     <<" checksum "<<std::hex<<hash<<std::dec<<std::endl;
        }
    }
}
