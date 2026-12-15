"""Exact propagation of a positive vector for the two-slope auxiliary hinge construction.
Uses Python integers and a stride-10 cumulative sum. No floating point decisions.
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
def run(n=240000,depth=26,num=544700,den=960000):
    assert n==240000
    verts=[(30000,54800),(33000,59000),(43500,70600),(52800,80000)]
    assert __debug__ and n%12000==0
    m=n//4; qlo=2*n//25; bot=-3*n//10; top=3*n//5
    def low_plan(q,i=None):
        # State stored as A=1000*n*alpha. Limit q is in bins.
        if i is None:
            u=min(2*m,q)
            a=min(u,n//3,m+max(0,200*q-56*n)//(12*13))
            A=125*n+105*q
        else:
            A=(263*n)//2+79*i
            u=q
            width,bound=limits(i,n,verts,n//3)
            a=min(u,u+width-ceiling((812*n)//5+1137*(i+1),1000))
        b=min(a,(n-a)//3); b-=(a-b)%2
        assert 0<b<=a<=n//3 and a+3*b<=n
        assert 80*n<=A<=200*n and a<=u<=2*m
        intervals=[(u-a,u),(u-(a+b)//2,u-(a-b)//2)]
        if i is not None and i<n//8:
            j=u-bound-4
            if min(j,u,m)>u-a:intervals.append((u-a,min(j,u,m)))
        c=(7*A)//1000
        parts=[]
        f=0
        for l,r in intervals:
            f+=max(0,r-m)-max(0,l-m)
            if l<m:parts.append((10*l+c,10*min(m,r)+c))
        return parts,f
    def high_plan(q,i=None):
        A=125*n+105*q if i is None else (263*n)//2+79*(i+1-2*m)
        assert 80*n<=A<=200*n
        c=(7*A)//1000
        # ceil((7*A/1000+10*(t+1-2m))/7)
        # = floor((ceil(7*A/1000)+6+10*(t+1-2m))/7)
        h=ceiling(7*A,1000)+6+10*(1-2*m)-7*bot
        return c+10*min(m,max(0,q)),c+10*m,h+10*max(m,q),h+30*m
    L=[low_plan(q) for q in range(qlo,top+1)]
    H=[high_plan(q) for q in range(bot,top+1)]
    T=[low_plan(((812*n)//5+1137*i)//1000,i) for i in range(m)]
    J=[high_plan(ceiling((812*n)//5+1137*(i+1-2*m),1000),i) for i in range(m,3*m)]
    def pref(V):
        # P[a+10*j] = sum_{0<=t<j} V[floor((a+10*t)/7)] for 0<=a<10.
        P=[0]*10
        add=P.append
        i=0
        for v in V:
            for _ in range(7):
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
    assert den*d>num*n*n*g and 1000*d<568*n*n*g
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
