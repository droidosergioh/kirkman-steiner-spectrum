// Check raw schedules independently of the JavaScript inspection routines.
// C++20 with OpenSSL's EVP digest interface. Run in the Reader directory.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/evp.h>

namespace {
int u=0,v=0;
using U = std::uint64_t;
using Label = std::uint16_t;
using std::string;
static_assert(std::endian::native==std::endian::little && sizeof(Label)==2);
void require(bool ok,const char* why) {
    if(!ok) throw std::runtime_error(why);
}
string digest(const std::vector<Label>& a) {
    unsigned char hash[EVP_MAX_MD_SIZE];
    unsigned n=0;
    require(EVP_Digest(a.data(),a.size()*sizeof(Label),hash,&n,EVP_sha256(),nullptr)
            && n==32,"digest computation failed");
    constexpr char hex[]="0123456789abcdef";
    string s;
    for(unsigned i=0;i<n;++i) {
        s+=hex[hash[i]>>4];
        s+=hex[hash[i]&15];
    }
    return s;
}
U inspect(const std::vector<Label>& a) {
    // All v-by-v incidences, indexed by person and partner. At the end
    // all bits except the diagonal and padding must be set. There are
    // exactly v(v-1) directed pair occurrences, so this also proves
    // uniqueness without making any assumptions on the construction.
    const int stride=(v+63)/64, rounds=(v-1)/2;
    std::vector<U> adj(v*stride);
    std::vector<int> seen(v,-1);
    auto edge=[&](int x,int y) { adj[x*stride+(y>>6)] |= U(1)<<(y&63); };
    U inside=0;
    for(int r=0;r<rounds;++r) {
        const Label* t=a.data()+r*v;
        for(int i=0;i<v;++i) {
            require(t[i]<v,"label outside the order");
            require(seen[t[i]]!=r,"person repeated in a round");
            seen[t[i]]=r;
        }
        for(int i=0;i<v;i+=3) {
            const int x=t[i],y=t[i+1],z=t[i+2];
            const int count=(x<u)+(y<u)+(z<u);
            require(count!=2,"marked subset is not closed");
            inside+=(count==3);
            edge(x,y);edge(x,z);edge(y,x);edge(y,z);edge(z,x);edge(z,y);
        }
    }
    for(int x=0;x<v;++x) for(int j=0;j<stride;++j) {
        U want=~U(0);
        if(j+1==stride && v%64) want=(U(1)<<(v%64))-1;
        if(j==x/64) want^=U(1)<<(x%64);
        require(adj[x*stride+j]==want,"missing or unexpected partner");
    }
    require(6*inside==U(u)*(u-1),"marked pair count");
    return 3*inside;
}
int run(int argc,char** argv) {
    require(argc==1 || argc==3,"usage: replay [first_k last_k]");
    const int lo=argc==1?1:std::stoi(argv[1]),hi=argc==1?154:std::stoi(argv[2]);
    require(1<=lo && lo<=hi && hi<=154,"invalid k range");
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::ifstream input("results/orders.csv");
    string s;
    require(bool(std::getline(input,s)) &&
        s=="v,u,rule,rounds,triples,pairs,inner_pairs,subproblems,sha256","ledger header");
    U pairs=0,inner=0,systems=0,rows=0;
    std::vector<Label> record;
    for(u=7;u<=927;u+=2) {
        if(u%6==5) continue;
        const int k=u/6;
        for(v=2*u+(u%6==1?1:3);v<=36*k+375;v+=6) {
            require(bool(std::getline(input,s)),"truncated ledger");
            ++rows;
            if(k<lo || hi<k) continue;
            std::istringstream ss(s);
            std::vector<string> col;
            for(string f;std::getline(ss,f,',');) col.push_back(f);
            const int r=(v-1)/2;
            require(col.size()==9 && std::stoi(col[0])==v && std::stoi(col[1])==u &&
                    std::stoi(col[3])==r && std::stoi(col[4])==r*v/3 &&
                    std::stoi(col[5])==r*v && std::stoi(col[6])==u*(u-1)/2,
                    "incorrect ledger entry");
            record.resize(v*r);
            require(bool(std::cin.read(reinterpret_cast<char*>(record.data()),
                        std::streamsize(2*record.size()))),"truncated input stream");
            inner+=inspect(record);
            require(digest(record)==col[8],"schedule digest disagrees with ledger");
            pairs+=r*v;
            ++systems;
        }
        if(u%6==3 && k>=lo && k<=hi && (k%10==0 || k==hi))
            std::cout<<"checked through k="<<k<<", schedules "<<systems
                     <<", pairs "<<pairs<<std::endl;
    }
    require(!std::getline(input,s) && input.eof() && rows==114730,"extra ledger data");
    require(std::cin.peek()==std::char_traits<char>::eof() && std::cin.eof(),"extra input data");
    if(lo==1 && hi==154)
        require(systems==114730 && pairs==466369134000ULL && inner==23379941739ULL,"totals");
    std::cout<<"PASS k "<<lo<<" to "<<hi<<", schedules "<<systems<<", pairs "<<pairs
             <<", marked pairs "<<inner<<", all partner lists and schedule digests agree.\n";
    return EXIT_SUCCESS;
}
}
int main(int argc,char** argv) {
    try { return run(argc,argv); }
    catch(const std::exception& e) {
        std::cerr<<"FAIL at v="<<v<<" u="<<u<<" ("<<e.what()<<")\n";
        return EXIT_FAILURE;
    }
}
