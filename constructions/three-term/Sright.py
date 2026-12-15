"""Exact propagation for THREE terms with signed memory.
Uses Python integers and a stride-37 cumulative sum. No floating point decisions.
"""
import sys,hashlib,time
from itertools import accumulate
from math import log,sqrt
def ceiling(a,b):return -((-a)//b)
def limits(i,n,verts,cap):
    if i<n//8:
        width=n//4
        bound=max(ceiling(2*y*(i+1),x+i+1) for x,y in verts)
    else:
        width=cap
        bound=None
        for (x,y),(t,v) in zip(verts,verts[1:]):
            if i<t:
                assert x<=i
                width=y+(i-x)*(v-y)//(t-x)
                break
    return width,bound
def run(n=240000,depth=26,num=538150,den=960000):
    assert n==240000
    verts=[(30000,50800),(33000,54600),(36000,57800),(38400,60000)]
    assert __debug__ and n%12000==0
    m=n//4; qlo=2*n//25; bot=-3*n//10; top=3*n//5
    def low_plan(q,i=None):
        # A=5000*n*alpha. Equal folded windows. Cut q is in bins.
        if i is None:
            u=min(2*m,q)
            a=min(u,m)
            A=653*n-260*q
        else:
            A=661*n-110*i
            u=q
            width,bound=limits(i,n,verts,m)
            a=min(u,u+width-ceiling(852*n+5815*(i+1),5000))
        assert 0<a<=m and 400*n<=A<=1000*n and a<=u<=2*m
        intervals=[(u-a,u)]*2
        if i is not None and i<n//8:
            j=u-4-bound
            if min(j,u,m)>u-a:intervals.append((u-a,min(j,u,m)))
        c=(25*A)//5000
        parts=[]
        f=0
        for l,r in intervals:
            f+=max(0,r-m)-max(0,l-m)
            if l<m:parts.append((37*l+c,37*min(m,r)+c))
        return parts,f
    def high_plan(q,i=None):
        A=653*n-260*q if i is None else 661*n-110*(i+1-2*m)
        assert 400*n<=A<=1000*n
        c=(25*A)//5000
        # ceil((25*A/5000+37*(t+1-2m))/25)
        h=ceiling(25*A,5000)+24+37*(1-2*m)-25*bot
        return c+37*min(m,max(0,q)),c+37*m,h+37*max(m,q),h+111*m
    L=[low_plan(q) for q in range(qlo,top+1)]
    H=[high_plan(q) for q in range(bot,top+1)]
    T=[low_plan((852*n+5815*i)//5000,i) for i in range(m)]
    J=[high_plan(ceiling(852*n+5815*(i+1-2*m),5000),i) for i in range(m,3*m)]
    def pref(V):
        # P[a+37*j] = sum_{0<=t<j} V[floor((a+37*t)/25)] for 0<=a<37.
        P=[0]*37
        add=P.append
        i=0
        for v in V:
            for _ in range(25):
                add(P[i]+v)
                i+=1
        return P
    def apply(V):
        x,y,f,g=V
        S=pref([0]*qlo+x);R=pref(y)
        def l(pair):
            parts,u=pair
            return u*f+sum(S[b]-S[a] for a,b in parts)
        def h(z):
            a,b,c,d=z
            return S[b]-S[a]+R[d]-R[c]
        return list(map(l,L)),list(map(h,H)),g,sum(map(l,T))+sum(map(h,J))
    # Use positive integer trial vectors. Truncations in their choice cost no rigor.
    # The output scales of apply are n,n,1,n^2. Common multiplier 16/9.
    v=([10000000]*len(L),[10000000]*len(H),10000000,10000000)
    for step in range(depth):
        a,b,c,d=apply(v)
        v=([16*t//(9*n) for t in a],[16*t//(9*n) for t in b],16*c//9,16*d//(9*n*n))
    a,b,c,d=apply(v)
    x,y,f,g=v
    assert min(min(x),min(y),f,g)>0
    def check(U,V,k):
        slack=min(den*t-num*k*s for t,s in zip(U,V))
        assert len(U)==len(V)
        j=min(range(len(U)),key=lambda j:U[j]/V[j])
        print('length',len(U),'min display',U[j]/(k*V[j]),'index',j,'min slack',slack)
        assert slack>0
    check(a,x,n);check(b,y,n);check([c],[f],1);check([d],[g],n*n)
    assert den*d>num*n*n*g and 1000*d<561*n*n*g
    digest=hashlib.sha256()
    for row in [x,y,[f,g],a,b,[c,d]]:
        for val in row:digest.update(int(val).to_bytes(8,'little'))
    print('n',n,'depth',depth,'sha256',digest.hexdigest())
    print('strict',num,den,'C nat',2*sqrt(2*log(den/num)),'C base2',2*sqrt(2*log(den/num,2)))
    return v
if __name__=='__main__':
    start=time.monotonic()
    run(*map(int,sys.argv[1:]))
    print('seconds',time.monotonic()-start)
