// Search primitive A <= B <= C <= H, with 2*n^2*D^4 <= H^4.
// For a hit we require equality of A^4+B^4 and 2*n^2*D^4-C^4.
// No floating-point operations or external libraries are used.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <map>
#include <tuple>
using namespace std;
using U = uint64_t;
U fourth(U x) { return x*x*x*x; }
struct Entry { U k; uint32_t next; uint16_t c,d; uint32_t n; };
int main(int argc,char** argv) {
    if (argc != 3) return 1;
    const int H = atoi(argv[1]), bits = atoi(argv[2]);
    if (H<1 || H>49000 || bits<10 || bits>26) return 2;
    vector<U> f(H+1);
    for(int i=0; i<=H; i++) f[i]=fourth(i);
    vector<uint32_t> table(1u<<bits);
    auto bucket=[bits](U x)->uint32_t {return ((x>>4)*11400714819323198485ULL)>>(64-bits);};
    vector<Entry> es(1);
    int n, count=0;
    while (cin>>n) {
        if (n<1 || n>1000000000) return 3;
        count++;
        U k = 2ULL*n*n;
        for(int d=1;fourth(d)<=f[H]/k;d+=2) {
            if(d%5==0 || d%29==0) continue;
            U rhs=k*fourth(d);
            int low=lower_bound(f.begin(),f.end(),(rhs+2)/3)-f.begin();
            for(int c=low;c<=H&&f[c]<=rhs;c++) {
                U rem=rhs-f[c]; auto idx=bucket(rem);
                es.push_back({rem,table[idx],(uint16_t)c,(uint16_t)d,(uint32_t)n});
                table[idx]=uint32_t(es.size()-1);
            }
        }
    }
    cerr<<count<<" targets, "<<es.size()-1<<" records, "<<(es.capacity()*sizeof(Entry)+table.size()*4)/1048576<<" MiB reserved\n";
    map<int,tuple<int,int,int,int>> hit;
    for(int b=1;b<=H;b++) for(int a=(b%2?0:1); a<=b; a+=(b%2?1:2)) {
        U s=f[a]+f[b];
        if(s>f[H]) break;
        for(uint32_t i=table[bucket(s)];i;i=es[i].next) {
            auto &e=es[i]; if(s!=e.k || e.c<b) continue;
            if(gcd(gcd(a,b),gcd((int)e.c,(int)e.d))!=1) continue;
            auto row=make_tuple((int)e.d,a,b,(int)e.c);
            auto it=hit.find(e.n);
            if(it==hit.end()||it->second>row) hit[e.n]=row;
        }
    }
    for(auto const& [m,r]:hit){auto [d,a,b,c]=r;
        cout<<m<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";}
}
