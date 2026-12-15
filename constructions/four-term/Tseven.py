"""Independent seven-class computation for the auxiliary hinge construction, fixed parameters only.
NumPy signed integers. Explicit size bounds before all large operations.
"""
from fractions import Fraction as F
import numpy as np
import hashlib,time
N=240000
n=N//4
vmin=N*8//100
hmin=-N*3//10
vmax=N*6//10
assert __debug__
S=F(7,25);T=F(69,200)
g=F(203,1250); slope=F(1137,1000)
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
def row(u,w,X,regular):
    if regular:
        start,end=S,T
    else:
        start,end=F(1,8),F(1,5)
    # w = current cut value for the main recursion, physical left edge for free.
    limits=[u,F(N,3),N*(F(1,4)+max(w-start,0)/(12*(end-start)))]
    if not regular:
        y=w+F(1,N)
        vertices=[(F(v,N),F(h,N)) for v,h in [(30000,54800),(33000,59000),(43500,70600),(52800,80000)]]
        if w<start:
            maximum=F(1,4)
        else:
            maximum=min([F(1,3)]+[b+(w-a)*(d-b)/(c-a) for (a,b),(c,d) in zip(vertices,vertices[1:])])
        limits=[u,u+floor(N*maximum)-ceil(N*(g+slope*y))]
    a=int(min(limits)//1)
    # pick the least inward displacement of corresponding ends
    inset=max(0,(4*a-N+5)//6)
    b=a-2*inset
    assert 0<b<=a<=min(u,N//3) and a+3*b<=N and (a==b or a+3*b+6>N)
    left=u-a
    r=left
    if not regular:
        assert u<=N//2 and u<=N*(g+slope*w)
        assert g+slope*y-F(left,N)<=maximum
        if y<=F(1,8):
            safe=min(F(u-4,N)-2*y*height/(y+v) for v,height in vertices)
            r=max(left,min(u,n,floor(N*safe)))
            if r>left:
                dl=(g+slope*w)*N-r
                assert all(dl>=4+N*2*y*a0/(y+x0) for x0,a0 in vertices)
                assert r<=n and left<r<=u
    return [X,left,u,left+inset,u-inset,r]
def shift(q):
    return N*125+105*q
def gen():
    for q in range(vmin,vmax+1):
        yield row(min(N//2,q),F(q,N),shift(q),True)
    for i in range(n):
        w=F(i,N)
        yield row(floor(N*(g+slope*w)),w,31560000+79*i,False)
def upper():
    for q in range(hmin,vmax+1):yield [shift(q),max(q,0)]
    for i in range(n,3*n):
        right=F(i+1,N)-F(1,2)
        yield [int((F(263,2000)+F(79,1000)*right)*N*1000),max(0,ceil((g+slope*right)*N))]
def prep(X,l,h,H=False):
    # A predecessor bin t congruent to j modulo 7 advances the new index by 10 each time.
    assert np.all((X>=80*N)&(X<=200*N)&(l<=h))
    if H:assert np.all((n<=l)&(h<=3*n))
    else:assert np.all((0<=l)&(h<=n))
    src=hmin if H else vmin
    j=np.arange(7,dtype='int64')[:,None]
    if H:
        y=X+0*j
        q=-np.floor_divide(-y*7-10000*(j+1-2*n),7000)
    else:
        q=(7*X+10000*j)//7000
    low=q+10*((l+6-j)//7)
    up=q+10*((h+6-j)//7)
    assert np.all((low>=src)&(low<=up)&(up<=vmax+10))
    return low-src,up-src

def go():
    start=time.monotonic()
    X,a,b,c,d,e=np.array(list(gen()),dtype='int64').T
    U,l=np.array(list(upper()),dtype='int64').T
    fcount=(b-n).clip(0)-(a-n).clip(0)+(d-n).clip(0)-(c-n).clip(0)
    p1,p2,p3=[prep(X,np.minimum(n,s),np.minimum(n,t)) for s,t in [(a,b),(c,d),(a,e)]]
    p4=prep(U,np.minimum(l,n),np.full_like(l,n))
    p5=prep(U,np.maximum(l,n),np.full_like(l,n*3),True)
    def prefix(V):
        T=np.zeros((len(V)+9)//10*10+10,dtype='int64')
        T[10:len(V)+10]=V
        return T.reshape(-1,10).cumsum(axis=0).ravel()
    def add(P,p):
        i,j=p
        return (P[j]-P[i]).sum(axis=0)
    def apply(x,y,f,t):
        # All prefixes <= (N+1)*M. Each positive difference sum <= N*M.
        # Free total <=4*N^2*M, comparisons with larger factors use Python ints.
        M=int(max(x.max(),y.max(),f,t))
        assert M<30000000 and 4*N*N*M<2**63 and 64*N*M*20000<2**63
        assert min(x.min(),y.min(),f,t)>0
        P=prefix(x);Q=prefix(y)
        lower=add(P,p1)+add(P,p2)+add(P,p3)+fcount*f
        upper=add(P,p4)+add(Q,p5)
        return lower[:-n],upper[:-2*n],t,int(lower[-n:].sum())+int(upper[-2*n:].sum())
    X0=np.full(vmax-vmin+1,10**7,dtype='int64')
    Y0=np.full(vmax-hmin+1,10**7,dtype='int64')
    A=(X0,Y0,10**7,10**7)
    scales=[N,N,1,N*N]
    for j in range(26):
        B=apply(*A)
        A=tuple(t*16//(9*k) for t,k in zip(B,scales))
    B=apply(*A)
    for u,v,k in zip(A,B,scales):
        # The two scalar cases in the largest scale are arbitrary-precision Python integers.
        m=960000*v-544700*k*u
        assert np.all(m>0)
        print('slack',m.min() if isinstance(m,np.ndarray) else m)
    assert not np.all(500*B[0]>284*N*A[0])
    digest=hashlib.sha256()
    for V in [A,B]:
        for row in V:digest.update(np.asarray(row,dtype='<u8').tobytes())
    print('sha256',digest.hexdigest())
    assert N==240000 and digest.hexdigest()=='2553750b50f4239382ec05730aa1eab969dc3a870eef05d54ffbf2ade2e61ce3'
    print('PASS 544700/960000 seconds',time.monotonic()-start)
if __name__=='__main__':go()
