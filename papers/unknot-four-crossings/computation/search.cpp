// KT03-H7-R43-R1. Full sublevel component, streaming the top layer.
// No reference is used for generation. No uniqueness of normal forms.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using u64=uint64_t;
constexpr int LO=84, HI=87, V=2*HI, E=2*V, LIMIT=500000;
void need(bool b,const char *why){if(!b)throw runtime_error(why);}
struct Word {
    int n=0;
    int8_t w[V]{},s[HI+1]{};
};
struct Move {
    int k,i,j,t;
    bool operator==(const Move &b)const{return k==b.k&&i==b.i&&j==b.j&&t==b.t;}
};
ostream &operator<<(ostream&o,const Move&m){return o<<m.k<<','<<m.i<<','<<m.j<<','<<m.t;}
ostream &operator<<(ostream&o,const Word&d){
    o<<d.n;
    for(int i=0;i<2*d.n;i++)o<<' '<<int(d.w[i]);
    for(int i=1;i<=d.n;i++)o<<' '<<int(d.s[i]);
    return o;
}
Word parse(const string &line){
    istringstream a(line);Word d;
    need(bool(a>>d.n)&&d.n>=LO&&d.n<=HI,"bad crossing number");
    for(int i=0,x;i<2*d.n;i++){need(bool(a>>x)&&x>=-d.n&&x<=d.n&&x!=0,"bad label");d.w[i]=x;}
    for(int i=1,x;i<=d.n;i++){need(bool(a>>x)&&(x==1||x==-1),"bad handedness");d.s[i]=x;}
    string tail;need(!(a>>tail),"extra input");return d;
}
inline int signof(int x){return x>0?1:-1;}
inline int after(int i,int l){return i+1==l?0:i+1;}
inline int before(int i,int l){return i==0?l-1:i-1;}
// Birth gaps are BEFORE visit i; a triangle edge starts AT visit i.
Word step(const Word&d,Move m){
    const int l=2*d.n;
    Word z=d;
    if(m.k==1||m.k==2){
        int x=d.n+1,y=x+1,p=(m.t&1)?-1:1,h=(m.t&2)?-1:1;
        need(m.i>=0&&m.i<l&&d.n+m.k<=HI,"birth bounds");
        z.n+=m.k;z.s[x]=h;
        int a=m.i;z.w[a++]=p*x;
        if(m.k==1) z.w[a++]=-p*x;
        else{
            need(m.j>=m.i&&m.j<l,"second gap bounds");
            z.s[y]=-h;z.w[a++]=p*y;
            copy(d.w+m.i,d.w+m.j,z.w+a);a+=m.j-m.i;
            z.w[a++]=-p*((m.t&4)?y:x);z.w[a++]=-p*((m.t&4)?x:y);
        }
        copy(d.w+(m.k==1?m.i:m.j),d.w+l,z.w+a);
    }else if(m.k<0){
        need((m.k==-1||m.k==-2)&&m.i>=1&&m.i<=d.n&&
             (m.k==-1?m.j==0:(m.i<m.j&&m.j<=d.n)),"delete bounds");
        int a=0;z.n=0;int8_t ren[HI+1];
        for(int b=1;b<=d.n;++b){
            if(b==m.i||b==m.j){ren[b]=0;continue;}
            ren[b]=++z.n;z.s[z.n]=d.s[b];
        }
        for(int b=0;b<l;b++){
            int v=d.w[b],u=ren[abs(v)];
            if(u)z.w[a++]=v>0?u:-u;
        }
        need(a==2*z.n&&z.n==d.n+m.k,"bad deletion");
    }else{
        need(m.k==3&&m.i>=0&&m.i<m.j&&m.j<m.t&&m.t<l&&
             m.j!=m.i+1&&m.t!=m.j+1&&after(m.t,l)!=m.i,"overlapping triangle");
        for(int e:{m.i,m.j,m.t})swap(z.w[e],z.w[after(e,l)]);
    }
    return z;
}
// Directed side 2e travels e -> e+1; 2e+1 goes backwards.
// Incoming sign q at j turns into -q*sign(w[j])*handedness at mate[j].
struct Surface{
    int len,faces=0,nd=0,nt=0,alt=0;
    int mate[V],fid[E];
    Move down[E],tri[E];
    explicit Surface(const Word&d){
        len=2*d.n;
        if(!len){faces=2;return;}
        int top[HI+1],bot[HI+1];
        fill(top,top+d.n+1,-1);fill(bot,bot+d.n+1,-1);
        for(int j=0;j<len;j++){
            int v=d.w[j];need(v&&abs(v)<=d.n,"label outside word");
            int &pos=v>0?top[v]:bot[-v];need(pos==-1,"repeated visit");pos=j;
        }
        int next[E];
        for(int j=0;j<len;j++){
            int v=d.w[j],u=mate[j]=v>0?bot[v]:top[-v];
            need(u>=0&&abs(d.s[abs(v)])==1,"missing mate/sign");
            int a=2*u,b=2*before(u,len)+1;
            if(signof(v)==d.s[abs(v)])swap(a,b);
            next[2*before(j,len)]=a;next[2*j+1]=b;
        }
        fill(fid,fid+2*len,-1);
        for(int b=0;b<2*len;b++)if(fid[b]<0){
            int p=b,q=0;
            do{
                need(fid[p]<0,"not an edge-side permutation");
                fid[p]=faces;p=next[p];++q;
            }while(p!=b);
            ++faces;
            if(q>3)continue;
            int x=b/2,y=next[b]/2,z=next[next[b]]/2;
            auto vertex=[&](int dir){return abs(d.w[(dir&1)?after(dir/2,len):dir/2]);};
            int a=vertex(b),c=vertex(next[b]);
            if(q==1){down[nd++]={-1,a,0,0};continue;}
            if(a==c)continue;
            auto rank=[&](int e){return (d.w[e]>0)+(d.w[after(e,len)]>0);};
            if(q==2){
                if(rank(x)==1){++alt;continue;}
                need(rank(x)+rank(y)==2&&d.s[a]==-d.s[c],"bad II");
                down[nd++]={-2,min(a,c),max(a,c),0};continue;
            }
            int h=vertex(next[next[b]]);
            if(a==h||c==h)continue;
            int bits=(1<<rank(x))|(1<<rank(y))|(1<<rank(z));
            if(bits!=7)continue;
            if(x>y)swap(x,y);
            if(y>z)swap(y,z);
            if(x>y)swap(x,y);
            tri[nt++]={3,x,y,z};
        }
    }
    bool sphere()const{return faces==len/2+2;}
    bool has(Move m)const{
        const Move *r=m.k==3?tri:down;
        int n=m.k==3?nt:nd;
        return find(r,r+n,m)!=r+n;
    }
    // Resolve all hash ties with full oriented cyclic strings.
    string key(const Word&d)const{
        need(len>0,"empty key");
        uint16_t a[2*V];
        for(int j=0;j<len;j++){
            int v=d.w[j],dist=mate[j]-j;if(dist<0)dist+=len;
            a[j+len]=a[j]=4*dist+2*(v>0)+(d.s[abs(v)]>0);
        }
        int best=0;
        for(int j=1;j<len;j++){
            int t=0;while(t<len&&a[j+t]==a[best+t])++t;
            if(t<len&&a[j+t]<a[best+t])best=j;
        }
        string r(2*len,' ');
        for(int j=0;j<len;j++){
            int u=a[best+j];r[2*j]=char(u/4);r[2*j+1]=char(u%4);
        }
        return r;
    }
};

// Every ordered pair of cut positions in traversal order, incl. equal.
// There is no shared-face filter and no exclusion of same-edge II.
// Alternative count check: matching sides of the two cuts on one face.
template<class F>
void births(const Word&d,const Surface&b,F emit){
    int l=2*d.n;
    if(d.n<HI)for(int i=0;i<l;i++)for(int mask=0;mask<4;mask++){
        Move m{1,i,0,mask};Word z=step(d,m);Surface r(z);
        need(r.sphere()&&r.has({-1,d.n+1,0,0}),"I did not invert");
        emit(z,r,m);
    }
    if(d.n+2>HI)return;
    for(int i=0;i<l;i++)for(int j=i;j<l;j++){
        int u=2*before(i,l),v=2*before(j,l),common=0,hits=0;
        need(b.fid[u]!=b.fid[u+1]&&b.fid[v]!=b.fid[v+1],"bridge");
        for(int a:{u,u+1})for(int c:{v,v+1})common+=b.fid[a]==b.fid[c];
        for(int mask=0;mask<8;mask++){
            Move m{2,i,j,mask};Word z=step(d,m);Surface r(z);
            if(!r.sphere())continue;
            need(r.has({-2,d.n+1,d.n+2,0}),"II did not invert");
            ++hits;emit(z,r,m);
        }
        if(hits!=2*common){
            cerr<<"II_COUNT "<<i<<' '<<j<<" actual "<<hits<<" expected "<<2*common<<'\n'<<d<<'\n';
            throw runtime_error("independent side-count mismatch");
        }
    }
}
struct Path{
    Move m[3]{};
    int size=0;
    Path with(Move a)const{
        need(size<3,"macro too long"); Path z=*this;z.m[z.size++]=a;return z;
    }
};
struct Node{Word d;int parent;Path path;};
struct Count{
    u64 kept=0,irr=0,altIrr=0,triIrr=0,ins1=0,ins2=0,same=0,expansions=0;
    u64 minus1=0,minus2=0,third=0,fold=0;
};
void checkStep(const Word&d,Move m,const Word&z){
    Surface b(d),r(z);need(b.sphere()&&r.sphere(),"replay sphere");
    if(m.k==1||m.k==2)need(r.has({-m.k,d.n+1,m.k==1?0:d.n+2,0}),"replay birth");
    else need(b.has(m)&&(m.k!=3||r.has(m)),"replay descent/third");
}
// Check both directed copies, then independently reduce one isolated
// block by an actual sequence of II moves. No fixed cut edge is assumed.
void block(const Word&d){
    need(d.n==LO,"start != 84");Word z;z.n=42;
    for(int j=0;j<84;j++){
        int v=z.w[j]=d.w[j];
        need(abs(v)<=42&&d.w[j+84]==v+signof(v)*42,"block visits");
    }
    for(int j=1;j<=42;j++){
        z.s[j]=d.s[j];need(d.s[j]==d.s[j+42],"block signs");
    }
    ofstream f("block.tsv");need(bool(f),"block file");
    f<<"start\t"<<z<<'\n';
    while(z.n){
        Surface b(z);need(b.sphere(),"block sphere");
        int j=0;while(j<b.nd&&b.down[j].k!=-2)++j;
        need(j<b.nd,"block II stalled");Move m=b.down[j];
        Word y=step(z,m);checkStep(z,m,y);f<<m<<'\t'<<y<<'\n';z=y;
    }
    f.close();need(bool(f),"block write");
}
struct Search{
    deque<Node> q;
    unordered_map<string,int> keys;
    vector<int> irreducible;
    Count ct[HI+1]{};
    ofstream tree, core;
    int source=-1;
    bool ready=false;
    chrono::steady_clock::time_point started=chrono::steady_clock::now();
    Search():tree("tree.tsv"),core("irreducible.txt"){
        need(bool(tree)&&bool(core),"cannot open output");
        keys.reserve(140000);
    }
    void trace(int at,Path extra,const char*file){
        vector<int> ids;
        for(int k=at;k>=0;k=q[k].parent)ids.push_back(k);
        reverse(ids.begin(),ids.end());
        ofstream f(file);need(bool(f)&&!ids.empty(),"trace file");
        Word d=q[0].d;f<<"start\t"<<d<<'\n';
        auto add=[&](Path p){
            for(int j=0;j<p.size;j++){
                Move m=p.m[j];Word z=step(d,m);checkStep(d,m,z);
                f<<m<<'\t'<<z<<'\n';d=z;
            }
        };
        for(int k:ids){
            add(q[k].path);
            const Word&b=q[k].d;
            need(d.n==b.n&&equal(d.w,d.w+2*d.n,b.w)&&
                 equal(d.s+1,d.s+1+d.n,b.s+1),"trace mismatch");
        }
        add(extra);f.close();need(bool(f),"trace write");
    }
    void place(const Word&d,const Surface&b,Path p){
        need(b.sphere()&&d.n<=HI,"bad offered surface");
        if(d.n<LO){
            trace(source,p,"descent.tsv");
            throw runtime_error("BELOW_84 inspect descent.tsv");
        }
        need(d.n<HI||!b.nd,"stored reducible top");
        int id=int(q.size());
        auto inserted=keys.emplace(b.key(d),id);
        if(!inserted.second)return;
        need(id<LIMIT,"node cap: inconclusive");
        q.push_back({d,source,p});Count&c=ct[d.n];++c.kept;
        tree<<id<<'\t'<<source<<'\t'<<d.n;
        for(int j=0;j<p.size;j++)tree<<'\t'<<p.m[j];
        tree<<'\n';
        if(!b.nd){
            ++c.irr;c.altIrr+=b.alt;c.triIrr+=b.nt;
            irreducible.push_back(id);core<<d<<'\n';
        }
    }
    // Every non-up edge. Above 86, one descent on the output of III
    // suffices: the inverse birth from its new parent will visit that
    // output again. This is NOT a normal-form computation.
    void edges(const Word&d,const Surface&b,Path p){
        Count &c=ct[d.n];++c.expansions;
        for(int j=0;j<b.nd;j++){
            Move m=b.down[j];if(m.k==-1)++c.minus1;else ++c.minus2;
            Word z=step(d,m);Surface r(z);place(z,r,p.with(m));
        }
        for(int j=0;j<b.nt;j++){
            ++c.third;Move m=b.tri[j];Word z=step(d,m);Surface r(z);
            need(r.sphere()&&r.has(m),"III reverse failed");
            if(d.n==HI&&r.nd){
                ++c.fold;Move a=r.down[0];Word y=step(z,a);Surface w(y);
                place(y,w,p.with(m).with(a));
            }else place(z,r,p.with(m));
        }
    }
    void report(ostream&out){
        out<<"n kept irr altIrr triIrr upI upII sameGapII expansions downI downII III folded\n";
        for(int k=LO;k<=HI;k++){
            Count&c=ct[k];out<<k<<' '<<c.kept<<' '<<c.irr<<' '<<c.altIrr<<' '<<c.triIrr
                <<' '<<c.ins1<<' '<<c.ins2<<' '<<c.same<<' '<<c.expansions
                <<' '<<c.minus1<<' '<<c.minus2<<' '<<c.third<<' '<<c.fold<<'\n';
        }
    }
    void run(const Word&start,int stop){
        Surface initial(start);place(start,initial,{});
        for(source=0;source<int(q.size());source++){
            if(source%1000==0||source==1){
                cerr<<"processed "<<source<<" kept "<<q.size()<<" seconds "
                    <<chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-started).count()<<'\n';
            }
            if(stop>0&&source>=stop){report(cout);return;}
            const Word&d=q[source].d;Surface b(d);
            edges(d,b,{});
            births(d,b,[&](const Word&z,const Surface&r,Move m){
                Count &c=ct[d.n];
                if(m.k==1)++c.ins1;
                else {++c.ins2;if(m.i==m.j)++c.same;}
                Path p=Path{}.with(m);
                if(z.n==HI)edges(z,r,p);
                else place(z,r,p);
            });
        }
        tree.close();core.close();need(bool(tree)&&bool(core),"output write failed");
        for(int k=LO;k<HI;k++){
            need(ct[k].expansions==ct[k].kept,"unprocessed");
            need(ct[k].ins1==u64(8*k)*ct[k].kept,"I coverage");
            if(k<=HI-2)need(ct[k].same==u64(8*k)*ct[k].kept,"same-gap coverage");
        }
        need(ct[HI].expansions==ct[HI].kept+ct[86].ins1+ct[85].ins2,"stream coverage");
        report(cout);
        cout<<"RAW_CLOSED q="<<q.size()<<" core="<<irreducible.size()<<endl;
        ready=true;
    }
    bool compare(const char*path){
        need(ready,"early comparison");
        ifstream f(path);need(bool(f),"reference missing");
        unordered_set<string> ref;
        string line;
        while(getline(f,line)){
            Word d=parse(line);Surface b(d);
            need(b.sphere()&&!b.nd,"reference not reduced");
            auto a=ref.insert(b.key(d));need(a.second,"reference repeated");
        }
        need(f.eof()&&!ref.empty(),"bad reference stream");
        size_t extra=0;
        for(int k:irreducible){
            const Word&d=q[k].d;Surface b(d);
            if(!ref.erase(b.key(d))){
                if(!extra)trace(k,{},"extra.tsv");
                ++extra;
            }
        }
        if(!ref.empty()){
            f.clear();f.seekg(0);ofstream missed("missing.txt");
            while(getline(f,line)){
                Word d=parse(line);Surface b(d);
                if(ref.count(b.key(d)))missed<<line<<'\n';
            }
            missed.close();need(bool(missed)&&f.eof(),"missing write");
        }
        cout<<"REFERENCE_ONLY extra="<<extra<<" missing="<<ref.size()<<endl;
        return !extra&&ref.empty();
    }
};
int main(int argc,char**argv){
    try{
        need(argc==3||argc==4,"usage: raw43 84.in comparison.txt [positive_step_limit]");
        int cap=0;
        if(argc==4){
            size_t got=0;cap=stoi(argv[3],&got);
            need(cap>0&&got==string(argv[3]).size(),"test limit");
        }
        ifstream f(argv[1]);string line;
        need(bool(getline(f,line)),"seed missing");Word start=parse(line);
        string other;need(!(f>>other),"more than one seed");
        cout<<"KT03-H7-R43-R1 seed "<<start<<endl;
        block(start);Search s;
        try{s.run(start,cap);}
        catch(...){
            if(s.source>=0&&s.source<int(s.q.size())){
                cerr<<"while processing "<<s.source<<'\n'<<s.q[s.source].d<<'\n';
                s.trace(s.source,{},"source.tsv");
            }
            throw;
        }
        if(cap){cout<<"TEST_ONLY no verdict\n";return 3;}
        need(s.ready,"incomplete");
        if(!s.compare(argv[2]))return 4;
        cout<<"CLOSED_AND_MATCHED"<<endl;return 0;
    }catch(const exception&e){cerr<<"STOP "<<e.what()<<endl;return 2;}
}
