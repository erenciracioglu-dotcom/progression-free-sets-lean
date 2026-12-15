# Choosing the smoothing measure and the set together

**Theorem.** Let $E$ be a nonempty subset of density $\alpha$ of a finite abelian group $G$ of odd order $N$. Write $L=\max(10,\log(2/\alpha))$. For some absolute $C$,
\[
        \#\{(x,y,z)\in E^3:x+y=2z\}
                  \ \ge\ N^2\exp\big(-C L^4(\log L)^3\big).                       \tag{1}
\]
The count includes the diagonal. In particular for an absolute $c>0$,
\[
       r_3(n)\ll n\exp\left(-c\left(\frac{\log n}
                       {(\log\log n)^3}\right)^{1/4}\right).                    \tag{2}
\]
By the classical lower bound of Rankin this implies $r_3(n)/r_k(n)\to0$ for every fixed $k\ge17$.

**Status.** Proved with a [Lean certificate](AHDocs.md) for (1) and (2), [replayed](AHverify.log) with Lean and Lean4Lean. No priority claim. The proof uses §§1–3 of [ACproof](ACproof.md) and the initial application of sifting in its §4. The literature and earlier steps are described in [LITERATURE](LITERATURE.md). In particular this uses the Kelley–Meka approach with the refinements by Bloom and Sisask and by Raghavan. The sampling approach in [AGproof](AGproof.md) motivated the argument below. The theorem does not require AG.

## 1. Overview

A large moment gives a set $P$ of log inverse density $O(L^2)$ on which the average autocorrelation of $A$ is large. The goal is to increase the density of $A$ on a Bohr set at rank cost $O(L^2(\log L)^2)$ **per unit of log increase**. The proof has three parts.

* Smooth the density of $A$ by an arbitrary probability measure and choose the measure and $P$ by maximizing a single function. This rewards both high correlation and a **small maximum** of the smoothed density. If the log maximum is $g$, one sifting constraint now costs $O(g)$.
* This choice makes the convolution associated with $P$ stable in $L^2$ when we pass to a subset, even one of very small relative size. We sample at several scales to find many shifts such that two translates of $P$ have a large **intersection**. Stability already implies the desired correlation at those shifts.
* The positive Fourier coefficients let us smooth again on a Bohr set while preserving the correlation. By the maximizing property the log maximum cannot drop too far. This pays for the factor $g$ in the rank cost. The last smoothing alone gives the density increment on the original set.

## 2. Setup

Use normalized convolution and densities as in [AC §1](ACproof.md). We can impose an absolute lower bound on $L$ throughout, by increasing the constant in (1). Put $R=\log L$. At one step of the density iteration, $E$ has current density $\alpha_*\ge\alpha$ on a regular Bohr set of rank $d\ge1$ and radius $r\le1/2$. As in AC, translations and restrictions are allowed. Either there are many triples, there is an early increment, or AC §§3–4 give the following data.

* $A$ has relative density $\beta\ge0.9995\alpha_*$ in a set of ambient density $b$ and $\beta^{-1}\le e^L$. Write $f=b\mu_A$.
* There is a regular Bohr set $U$ of rank $d$ and radius at least $r(c_0/d)^{O(1)}$ containing a nonempty $P_0$ with
\[
 \log(|U|/|P_0|)\le C_0 L^2,\qquad
     \mathbb E_{p,q\in P_0}(f\circ f)(p-q)/b\ge 1.03 .                         \tag{3}
\]
Here and below points chosen from sets are independent and uniform unless otherwise specified.

Use $h_0=c_1/d$ as in AC and $U^+=U_{1+h_0}$, so $|U^+|\le2|U|$. Let $M=\lceil L^4\rceil$, and take a regular $Q=U_\rho$ with $h_0/(8M)\le\rho\le h_0/(4M)$. Define $U_t=U+t(Q-Q)$ for integers $0\le t\le M$ in the rest of this proof, where $t(Q-Q)$ is a sum of $t$ copies and $0(Q-Q)=\{0\}$. All these sets lie in $U^+$. In particular $U_0=U$ under this convention.

For a smoothed function $h=f*\psi$, where $\psi$ is any probability density on $G$ including point masses, put
\[
 g=\max(1,\log\|h\|_\infty),\qquad F=(h\circ h)/b,\qquad
 \mathcal E(Y,Z)=\mathbb E_{y\in Y,z\in Z}F(y-z),\quad
 \sigma(Y)=\mathcal E(Y,Y).
\]
We have $1\le g\le L$, $\mathbb E h=b$, $0\le F\le e^g$. Define the vector $u_Y=h*\widetilde{\mu_Y}/\sqrt b$ in normalized $L^2(G)$. Then
\[
  \langle u_Y,u_Z\rangle=\mathcal E(Y,Z),\qquad
              \|u_Y\|_2^2=\sigma(Y),\qquad F(0)\ge \sigma(Y).                    \tag{4}
\]
Translation of a set translates its vector isometrically. The functions $F,\mathcal E,\sigma$ depend on $h$.

## 3. The maximizing choice

Fix
\[
       D=C_2 L^2,\qquad \phi(z)=\log(1+z)+(R/L)z\quad(z\ge0),
       \qquad \epsilon=10^{-3}.
\]
The absolute constant $C_2$ is sufficiently large, in particular $C_2\ge10^4(C_0+1)$. Maximize
\[
         \log(|P|/|U|)-t+
           D\left(\phi(\log\sigma(P))-\epsilon\frac{\log g}{R}\right)            \tag{5}
\]
over all $\psi$, $0\le t\le M$ and nonempty $P\subseteq U_t$ with $\sigma(P)\ge1$. Existence follows from compactness of the probability simplex, finiteness and (3). Fix a maximizer. Abbreviate
\[
     \sigma=\sigma(P),\quad z=\log\sigma,\quad
          s=\frac{1}{\phi'(z)}=\left(\frac1{1+z}+\frac RL\right)^{-1}.
\]
For $h=f$, $t=0$, $P=P_0$, (5) exceeds $0.026D$. Since $|P|\le2|U|$, for sufficiently large $L$ this gives
\[
  0.01\le z\le g,\qquad
  \tfrac12\le s\le\min(2g,L/R),\qquad
  \log(|U^+|/|P|)+t\le D(2+\log(1+g)+Rg/L)=:C_{\rm in}.                        \tag{6}
\]
In particular $t<M$.

Here are three consequences for this fixed $h$.

1. If $\varnothing\ne V\subseteq P$ and $|V|\ge e^{-a}|P|$ with $0\le a\le D/10$, then
\[
                          \sigma(V)\le\sigma e^{2sa/D}.                        \tag{7}
\]
Indeed if the log increases, $\phi$ increases by at most $a/D$. Increasing $z$ by $2sa/D$ would increase $\phi$ by at least $(2sa/D)/(1.2s)$, by its derivative and $s\le1+z$.
2. For every $p\in P$,
\[
             \mathcal E(\{p\},P)\ge(1-2s/D)\sigma.                              \tag{8}
\]
For $n=|P|=1$ this holds directly. Otherwise delete $p$ and use (7) with $a=\log(n/(n-1))\le 1/(n-1)$. The remaining set has self-correlation at most $\sigma(1+4s/(D(n-1)))$. Subtract $(n-1)^2$ times this bound from $n^2\sigma$. The actual difference before bounding is $2n\mathcal E(\{p\},P)-F(0)$. Use (4). Thus every nonempty $V\subseteq P$ has $\mathcal E(V,P)\ge(1-2s/D)\sigma$, and by Cauchy–Schwarz $\sigma(V)\ge(1-4s/D)\sigma$.
3. For $100\le K\le D/100$, no $Y\subseteq U_{t+1}$ can satisfy
\[
       |Y|\ge e^{K/2}|P|,\qquad
       \log\sigma(Y)\ge z-10v,\qquad v=10^{-4}sK/D.                            \tag{9}
\]
Indeed $10v\le10^{-5}(1+z)<z$. On $[z-10v,z]$ the derivative of $\phi$ is at most $2/s$. This choice of $Y$ would improve (5) by at least $K/2-1-20Dv/s>0$.

## 4. Sifting with a bounded nonnegative function

Let $p_1,p_2$ be probability laws on points of $G$, of maximum atoms $m_1,m_2$. Suppose
\[
             \mathbb E_{p_1,p_2} F(y-z)^j\ge u^j,\qquad j\ge1
\]
for an integer $j$ and $u\ge1$. For any $a>0$ there are nonempty ordinary subsets $Y_i$ of the respective supports with
\[
       |Y_i|\ge e^{-gj}/(8m_i),\qquad
           \Pr_{Y_1,Y_2}[F(y-z)<ue^{-a}]\le2e^{-ja}.                           \tag{10}
\]
To see this, take $j$ independent uniform shifts $w_k$ on the group. Multiply the two laws by the same function $p(y)=\prod_k e^{-g}h(y+w_k)\le1$. Write $z_i$ for the retained masses. Then
\[
     \mathbb E z_i=(be^{-g})^j,\qquad
     \mathbb E z_1z_2\ge(be^{-2g}u)^j.
\]
Choices where either mass is below $(e^{-g}u)^j/4$ contribute at most half this lower bound. The expected retained mass of bad pairs is at most $(be^{-2g}u)^j e^{-ja}$. Average with weights $z_1z_2$ on the remaining choices and normalize both laws. For some choice the bad fraction is at most $2e^{-ja}$ and the maximum atoms are at most $4e^{gj}m_i$. Replace the first law by a uniform set of $\max(1,\lfloor 1/(4e^{gj}m_1)\rfloor)$ points in its support with the smallest bad fractions against the second law. This cannot increase the bad fraction, by filling the smallest values first subject to the bound on the atom. Then do the same for the second law. This proves (10). The sets can be different even if both input laws are the same.

## 5. Sampling parameters

Take $\kappa=10^{-13}$, $\delta=10^{-36}$, and write
\[
      H=g+R,\qquad K_*=\frac{\kappa D}{s+R}.
\]
Start with $K_0=D/100$, halve successively and end at the first $\ell$ with $K_\ell\le K_*$. Thus $K_\ell>K_*/2$. At level $i$, write
\[
     K=K_i,\qquad v=10^{-4}sK/D,\qquad B=B_i=\frac{\delta K}{H(1+1/v)}.          \tag{11}
\]
These choices ensure the following estimates, all uniform in $g$ and $s$ subject to (6).
\[
 \begin{split}
 &\ell+1=O(R),\qquad 1/v=O(R),\qquad B\gg R,\\
 &\sum_{i=0}^\ell\left( 10 B_i+100g(1+1/v_i)\right)\le 10^{-9}K_* .             \tag{12}
 \end{split}
\]
For the first line, $1/v\ll(s+R)/s$ and
\[
   B\gg \frac{D s}{H(s+R)^2}.
\]
When $s\ge R$ use $s\le L/R$, $H\le2L$ to get $B\gg R$. Otherwise $B\gg L/R^2$. In the second line $\sum B_i\le\delta D/(50 H)$, and $(s+R)/H\le2$. The reciprocal $1/v_i$ doubles until it is $O(R)$. The remaining sum is $O(gR)$, bounded by any desired small multiple of $K_*$ by increasing $C_2$ since $gR(s+R)=O(L^2)$. This last choice is independent of the one in (3).

We maintain a nonempty shift set $X\subseteq Q$ and a set $W$, with a source $S_x\subseteq P$ for each $x\in X$ satisfying
\[
        S_x+x\subseteq W,\qquad |W|\le e^C|P|,\qquad
      |S_x|\ge e^{-c}|P|.
\]
Initially $X=Q$, $S_x=P$, $W=U^+$, $C=C_{\rm in}$ and $c=0$. The initial containment follows from $P\subseteq U_t$ and the choice of $\rho$. At later levels take $C=K_{i-1}=2K$. For $c$ use the sum of the terms of the second line of (12) for **previous** levels.

## 6. One sampling step

By (8), for each $x$ the self-correlation of $S_x$ is at least $\sigma e^{-v/2}$. This follows from $K\ge K_*/2\to\infty$ and $s/D=o(1)$. Apply (10) on two copies of $S_x$, with $u=\sigma e^{-v/2}$, $j=\lceil 30/v\rceil$ and $a=v/2$, using Jensen's inequality for the moment. This gives $T_x,R_x\subseteq S_x$ with
\[
 \begin{split}
       |T_x|,|R_x|&\ge e^{-c'}|P|,\quad c'=c+100g(1+1/v),\\
       \Pr_{T_x,R_x}[F(y-z)<w]&\le10^{-4},\qquad w=\sigma e^{-v}.
 \end{split}                                                                  \tag{13}
\]
In particular $c'\le10^{-9}K_*$.

Set $m=\lceil 10 C/B\rceil$. For $q\in W$ let
\[
             p_x(q)=\Pr_{y\in T_x}[F(y+x-q)\ge w].
\]
Sample $m$ independent points from $T_x$, shift by $x$ and call the tuple a success at $q$ if at least half its entries satisfy the test. If $p_x(q)<e^{-4B}$, the probability of success at $q$ is at most $2^m e^{-2mB}\le e^{-mB}$. With probability at least $1/2$ the tuple has both properties below.

* It succeeds at at least $9/10$ of $R_x+x$.
* It succeeds at at most $e^{-c'}|P|/10$ points $q\in W$ having $p_x(q)<e^{-4B}$.

For the first property the expected fraction of failures is at most $2\cdot10^{-4}$ by (13). For the second, the expected number is at most $e^{C-mB}|P|$. Use Markov's inequality and $mB\ge10C$, $c'\le C$.

Count the good tuples, all of which lie in $W^m$. There is one tuple common to all $x$ in some $X'\subseteq X$ satisfying
\[
                       |X'|\ge\tfrac12 e^{-m(C+c')}|X|.                         \tag{14}
\]
Choose any $a\in X'$. By applying the first property at $a$ and the second at $x$, we have for every $x\in X'$
\[
                    \Pr_{q\in R_a+a}[p_x(q)\ge e^{-4B}]\ge4/5.                  \tag{15}
\]

Take a uniform $x\in X'$ and then a uniform $y\in T_x$. Denote the law of $y+x$ by $\nu$. Put
\[
                    W'=\{b':\nu(b')\ge e^{-K}/|P|\}.
\]
Here $\nu(b')$ is the probability of a point. Thus $|W'|\le e^K|P|$. Let $q$ be independent, uniform on $R_a+a$. We claim
\[
                \Pr[y+x\notin W',\ F(y+x-q)\ge w]<e^{-10B}.                     \tag{16}
\]

Indeed otherwise the law of $y+x-a$ conditioned on $y+x\notin W'$ has maximum atom at most $e^{10B-K}/|P|$. It is supported in $U_{t+1}$ and independent of $q-a$, which is uniform in $R_a$. The conditional probability of passing the test is at least $e^{-10B}$. For $j=\lceil 10B/v\rceil$ this gives moment norm at least $w e^{-10B/j}\ge\sigma e^{-2v}>1$. Apply (10) with $u=\sigma e^{-2v}$ and $a$ in that lemma equal to $v$. It gives sets $Y\subseteq U_{t+1}$ and $Z\subseteq R_a$ with
\[
    |Y|\ge e^{K-10B-gj}|P|/8,\qquad |Z|\ge e^{-c'-gj}|P|/8,\qquad
               \mathcal E(Y,Z)\ge(1-2e^{-10B})\sigma e^{-3v}\ge\sigma e^{-4v}.
\]
The final inequality uses (12). We have $gj\le10\delta K+g$ by (11), $B\le\delta K$, and $c'+g+\log8\le10^{-7}K$ for sufficiently large $C_2,L$ by (12). In particular $|Y|\ge e^{K/2}|P|$ and $|Z|\ge e^{-10^{-6}K}|P|$. Equation (7) gives $\sigma(Z)\le\sigma e^v$. By (4), $\sigma(Y)\ge\sigma e^{-9v}$, contradicting (9). This proves (16).

Retain at least half of $X'$ by requiring the probability in (16) conditional on $x$ to be at most $2e^{-10B}$. For every retained $x$, (15) gives
\[
              \Pr_{y\in T_x}[y+x\in W']\ge(4/5)e^{-4B}-2e^{-10B}
                                     \ge e^{-5B}.
\]
Take all these $y$ as the next source $S'_x$. The conditions of §5 hold at the next level, with $C$ replaced by $K$ and $c$ increased according to (12). At the last level keep the resulting sets.

## 7. Intersections of translates

At the end let $X$ be the retained set of shifts. The total log cost of (14) and the subsequent deletions is
\[
                \log(|Q|/|X|)\ll\sum_{i=0}^\ell C_i^2/B_i\ll D g R^2.           \tag{17}
\]
Here $C_i$ denotes the current value of $C$. Indeed $c'\le C_i$, $B_i\le C_i$. At the first level $1/B_0\ll H/D$, and
\[
     H(2+\log(1+g)+Rg/L)^2\ll g R^2.
\]
For $g\ge R$ use $H\le2g$. For $g<R$ use $\log^2(1+g)\ll g$ and $Rg/L\le1$ for large $L$. At later levels $C_i=2K_i$ and
\[
                  C_i^2/B_i\ll H(K_i+D/s).
\]
Use $\sum K_i\ll D$, $\ell=O(R)$, $s\ge1/2$ and $H\ll gR$.

The sets $S_x+x$ now have size at least $e^{-10^{-9}K_*}|P|$ and lie in a common $W$ of size at most $e^{K_*}|P|$. Summing the squares of the incidence counts on $W$ gives
\[
          \mathbb E_{a,x\in X}|(S_a+a)\cap(S_x+x)|\ge e^{-2K_*}|P| .
\]
Since these intersections have size at most $|P|$, there are $a\in X$ and $Z\subseteq X$ with $|Z|\ge e^{-3K_*}|X|$ such that for every $x\in Z$
\[
                 I_x=(S_a+a)\cap(S_x+x),\qquad |I_x|\ge e^{-3K_*}|P|.
\]
By (7), (8) and the translation rule in (4),
\[
 \begin{split}
   \|u_{I_x}-u_{P+x}\|_2^2
     &\le \sigma\left(\exp(6sK_*/D)-1+4s/D\right)\\
     &\le 16\kappa\frac{s}{s+R}\,\sigma .
 \end{split}
\]
The same holds for $P+a$. Thus, writing
\[
    G_0(w)=\mathbb E_{p,q\in P} F(p-q+w),\qquad \eta=\kappa s/(s+R),
\]
the squared triangle inequality and equal norms give
\[
                G_0(x-a)\ge(1-32\eta)\sigma\qquad(x\in Z),
          \qquad \log(|Q|/|Z|)\ll D g R^2.                                     \tag{18}
\]

## 8. The density increment

The Fourier coefficients of $G_0$ are $|\widehat h|^2|\widehat{\mu_P}|^2/b\ge0$, of sum $\sigma$. Averaging (18) shows the sum on $|\widehat{\mu_Z}|<1/2$ is at most $64\eta\sigma$, by taking real parts. Apply [AC §2.1](ACproof.md) in $Q$ at precision $\eta$ to obtain a regular Bohr set $V$ with
\[
    \operatorname{rank}V\le d+O(L^2 g R^2),\qquad
     \operatorname{rad}V\ge r(dL)^{-O(1)}.                                     \tag{19}
\]
Here $\eta^{-1}=O(R)$, and all other factors in the radius cost are polynomial in $d,L$. On the half-spectrum $|\widehat{\mu_V}|\ge1-\eta$. Put $h'=h*\mu_V$ and use primes for the corresponding quantities of §2. It follows that
\[
              \sigma'(P)=\sum_\chi\widehat G_0(\chi)|\widehat{\mu_V}(\chi)|^2
                    \ge (1-70\eta)\sigma.
\]
In particular $z'=\log\sigma'(P)\ge z-140\eta\ge0.009$ and
\[
               \phi(z)-\phi(z')\le 280\eta/s\le 280\kappa/R .
\]
Since $h'=f*(\psi*\mu_V)$ is eligible with the same $P,t$, (5) forces
\[
                    \epsilon\log(g/g')\le280\kappa,\qquad g'\ge g/2.            \tag{20}
\]
If $g>2$, this gives $\log\|h'\|_\infty\ge g/2$. For $1\le g\le2$ use $\|h'\|_\infty\ge\sigma'(P)\ge e^{0.009}$. In either case $\|f*\mu_V\|_\infty\ge\|h'\|_\infty$, since convolution with $\psi$ is averaging. Thus the set $A$ has relative density at least $\lambda\alpha_*$ in some translate of $V$ with $\log\lambda\ge0.003g$, using $\beta\ge0.9995\alpha_*$. This step uses only $V$ as the next Bohr set. The probability measure $\psi$ in (5) imposes no rank or radius conditions on that set.

## 9. Global bounds

Start with the trivial character and radius $1/2$ on $G$. As long as the good triple count in AC §3 has not occurred, (19)–(20) or the early increment there gives a fixed factor density increase, with rank cost $O(L^2R^2\log\lambda)$ and log inverse radius cost $O(\log(dL))$. Since $\sum\log\lambda\le L$, the rank is $O(L^3R^2)$ and the log inverse radius is $O(LR)$. The good count must occur before the relative density exceeds one. Both regular windows there have density at least $\exp(-O(L^4R^3))$ by AC (3). Undoing all restrictions and translations, which cannot increase the number during the iteration, proves (1).

Embed $[1,n]$ in the cyclic group of order $2n+1$. Midpoint equations on these representatives hold as integer equations. For a nonempty progression-free set $A$ the count is $|A|\le n$, so $\log n\ll L^4(\log L)^3$ with $L$ comparable to $\log(2n/|A|)$. If $L\le\log n$ use $\log L\le\log\log n$ and solve. If $L>\log n$ the conclusion is immediate. This proves (2). Finally $r_k(n)\ge r_{17}(n)\ge n\exp(-O((\log n)^{1/5}))$ for $k\ge17$ by Rankin's lower bound (see also [O'Bryant](https://arxiv.org/abs/0811.3057)), giving the stated comparison. $\square$


## 10. Finite checks

Run `python -I AHcheck.py` here. The [test program](AHcheck.py) uses rational arithmetic for the first variation under deletion, overlaps, identities with soft weights in (10), and conversion to uniform subsets. The [run](AHcheck.log) tested 67,680 deletions and 13,477 intersections on cyclic groups of orders 3, 5, 7 and 9. Using the wrong sign in one translation fails 4,935 checks. There were 250 weighted moment tests on cyclic groups of odd orders 3 through 11, including unequal inputs, constant densities and nonconstant densities. Of these, 199 met the moment bound and 152 of those had positive bad weight. The separate numerical check of scale choices (11)–(17) used 500 trials with 39,170 levels. These are mechanism tests, with the inequalities proved for general parameters in the argument above.

