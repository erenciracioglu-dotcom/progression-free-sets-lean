// Independent integer check for the three-term signed state construction.
// For each row, separate the previous level j by j mod 25, sum every 37th entry.
// 64-bit proof of bounds in STproof.md. Run with assertions enabled.
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <vector>
#include <cassert>
using namespace std;
using I = long long;
constexpr I N=240000, m=N/4, Lmin=N*2/25, Hmin=-N*3/10, endq=N*3/5;
constexpr I TARGET=538150, BASE=960000;
I dn(I a,I b){
    return a>=0?a/b:-((-a+b-1)/b);
}
I up(I a,I b){return -dn(-a,b);}
struct Values{
    vector<I> lo,hi;
    I old,now;
    Values(I x):lo(endq-Lmin+1,x),hi(endq-Hmin+1,x),old(x),now(x){}
    void write(FILE* f)const{
        assert(fwrite(lo.data(),8,lo.size(),f)==lo.size());
        assert(fwrite(hi.data(),8,hi.size(),f)==hi.size());
        assert(fwrite(&old,8,1,f)==1);
        assert(fwrite(&now,8,1,f)==1);
    }
    void check()const{
        auto val=[](I x){assert(0<x&&x<=30000000);};
        val(old);val(now);
        for(I x:lo)val(x);for(I x:hi)val(x);
    }
    void scale(){
        for(I&x:lo)x/=N*9/16;
        for(I&x:hi)x/=N*9/16;
        old=old*16/9; now/=N*N*9/16;
    }
};
static vector<I> sums(const vector<I>&x){
    vector<I> a(37+x.size(),0);
    for(size_t i=0;i<x.size();++i)a[i+37]=a[i]+x[i];
    return a;
}
struct Step{
    vector<I> l,h;
    I f;
    Step(const Values&u):l(sums(u.lo)),h(sums(u.hi)),f(u.old){}
    // State numerator a in units of 1/(10000*N).
    I range(I a,I left,I right,bool high)const{
        if(left>=right)return 0;
        assert(800*N<=a&&a<=2000*N);
        assert(high?(left>=m&&right<=3*m):(left>=0&&right<=m));
        auto& S=high?h:l;
        I val=0;
        for(I j=left;j<min(left+25,right);j++){
            I nterms=(right-j+24)/25;
            I q=high?up(a+14800*(j+1-N/2),10000):dn(a+14800*j,10000);
            I k=q-(high?Hmin:Lmin);
            assert(k>=0&&k+37*nterms<I(S.size()));
            val+=S[k+37*nterms]-S[k];
        }
        return val;
    }
    I high(I a,I cut)const{
        I x=max(cut,0LL);
        return range(a,x,m,false)+range(a,max(m,x),3*m,true);
    }
    I low(I a,I left,I right,I extra)const{
        assert(0<=left&&left<right&&right<=2*m&&right-left<=m);
        I val=range(a,left,min(m,right),false)+max(0LL,right-max(m,left))*f;
        return 2*val+range(a,left,extra,false);
    }
    Values operator()(I last)const{
        Values v(0);
        for(I q=Lmin;q<=endq;q++){
            I right=min(q,N/2);
            v.lo[q-Lmin]=low(1306*N-520*q,max(0LL,right-m),right,0);
        }
        for(I q=Hmin;q<=endq;q++)v.hi[q-Hmin]=high(1306*N-520*q,q);
        v.old=last;
        for(I i=0;i<3*m;i++){
            if(i>=m){
                I w=i+1-N/2;
                v.now+=high(1322*N-220*w,up(1704*N+11630*w,10000));
            }else{
                I len=m;
                if(i>=N/8){
                    // All slopes decrease. Take the minimum of the extended lines.
                    len=min({m, 50800+dn(19*(i-30000),15),
                        54600+dn(16*(i-33000),15),
                        57800+dn(11*(i-36000),12)});
                }
                I left=max(0LL,up(1704*N+11630*(i+1),10000)-len);
                I right=dn(1704*N+11630*i,10000);
                I stop=left;
                if(i<m/2){
                    I r=i+1;
                    I x=right-4;
                    I cap=min({m,right,dn(x*(r+30000)-101600*r,r+30000),
                              dn(x*(r+33000)-109200*r,r+33000),
                              dn(x*(r+36000)-115600*r,r+36000),
                              dn(x*(r+38400)-120000*r,r+38400)});
                    stop=max(left,cap);
                }
                v.now+=low(1322*N-220*i,left,right,stop);
            }
        }
        return v;
    }
};
int main(){
    static_assert(sizeof(I)==8&&(N*N)%BASE==0);
    Values v(10000000);
    for(int r=0;r<26;++r){
        v.check();
        v=Step(v)(v.now);
        v.scale();
    }
    v.check();
    Values w=Step(v)(v.now);
    auto test=[](auto& x,auto& y){
        I margin=9223372036854775807LL;
        for(size_t i=0;i<x.size();++i){
            I gap=BASE*y[i]-TARGET*N*x[i];
            assert(gap>0);
            margin=min(gap,margin);
        }
        printf("size %zu slack %lld\n",x.size(),margin);
    };
    test(v.lo,w.lo);test(v.hi,w.hi);
    I fmargin=BASE*w.old-TARGET*v.old;
    I divided=w.now-(N*N/BASE)*TARGET*v.now;
    assert(fmargin>0&&divided>0);
    assert(w.now<(N*N/1000)*561*v.now);
    printf("scalar slack %lld, last slack divided by 960000 %lld\n",fmargin,divided);
    FILE*out=fopen("Svector.bin","wb");assert(out);
    v.write(out);w.write(out);assert(fclose(out)==0);
    printf("PASSED 538150/960000\n");
}
