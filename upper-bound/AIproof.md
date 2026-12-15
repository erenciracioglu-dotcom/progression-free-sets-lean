# Density increments from successively more accurate smoothings

**Theorem.** For every nonempty set $E$ of density $\alpha$ in a finite abelian group of odd order $N$, let $L=\max(10,\log(2/\alpha))$. There is an absolute constant $C$ such that
\[
       \#\{(x,y,z)\in E^3:x+y=2z\}\ \ge\ N^2\exp(-C L^4 \log L).             \tag{1}
\]
The diagonal is included. For an absolute $c>0$ this gives
\[
             r_3(n)\ll n\exp\left(-c(\log n/\log\log n)^{1/4}\right).        \tag{2}
\]
Consequently $r_3(n)=o(r_k(n))$ for every fixed $k\ge17$ by Rankin's lower bound. The power in (2) is the same as in [AH](AHproof.md). The power of $\log\log n$ inside the fourth root has dropped from three to one.

**Status.** Proved, with a [Lean certificate](AIDocs.md) for (1)–(2). No priority claim. See [LITERATURE](LITERATURE.md) for background and the earlier work of Kelley and Meka, Bloom and Sisask, and Raghavan. The input to this argument is the single local sifting step of [AC §§1–4](ACproof.md). We also use the weighted sifting lemma [AH §4](AHproof.md). The rest is given below.

## 1. Strategy

We will obtain an increase by a factor $\lambda$ in local density at a cost of $O(L^2\log\lambda)$ extra frequencies. The key issue is that the cost of each sampling round depends on the **maximum** of the function being sampled. A large maximum can be useful if it persists after averaging over a regular Bohr set.

We first maximize over both a set $P$ and a smoothing $h$ of the local density. The score has a bounded reward for correlation and an additional reward when the log correlation is comparable to the log maximum. The choice ensures that $P$ continues to give essentially the same convolution vector on passing to a moderately large subset.

For each of a sequence of accuracies, find the smallest log maximum of a further smoothing that still gives the required correlation at $P$. Stop the first time this cost grows by at most a large constant factor. Until then it has been growing geometrically, so the final cost pays for all earlier rounds. At each round we sample using **that round's smoothing**. Stability on subsets allows the sampling to proceed with these different functions. Any growth in a round would imply growth for the original maximizing choice, by contraction in $L^2$.

Finally an intersection argument gives a Bohr smoothing accurate enough to incur at least the penultimate cost. This pays for the entire rank increase. In particular we need no factor $\log L$ for the number of accuracies or for the initial log inverse density of $P$.

## 2. Initial data

Use uniform probability on $G$, normalized convolution, $\widetilde h(x)=h(-x)$, $h\circ h=h*\widetilde h$, and $\mu_A=1_A/\mu(A)$ for a nonempty set. We can take $L$ above any required absolute constant throughout, increasing $C$ in (1) if necessary.

At a step of the iteration, the current density is $\alpha_*\ge\alpha$ on a regular Bohr set of rank $d\ge1$ and radius $\rho\le1/2$. By [AC §§3–4](ACproof.md), we have either a good triple count, an early density increment, or the following data after translation and restriction.

* $A$ has relative density $\beta\ge0.9995\alpha_*$ in a window of ambient density $b$, with $\beta^{-1}\le e^L$. Put $f=b\mu_A$.
* A regular Bohr set $U$ of rank $d$ and radius at least $\rho(c_0/d)^{O(1)}$ contains $P_0$ satisfying
\[
    \log(|U|/|P_0|)\le C_0 L^2,\qquad
    \mathbb E_{p,q\in P_0}(f\circ f)(p-q)/b\ge1.03.                           \tag{3}
\]

Put $h_0'=c_1/d$ as in [AC §1](ACproof.md), so $U^+=U_{1+h_0'}$ has size at most $2|U|$ in Bohr dilation notation. Choose a regular Bohr set $Q$ by dilating $U$ by a factor between $h_0'/(8M)$ and $h_0'/(4M)$, where $M=\lceil L^4\rceil$. For $0\le t\le M$ set $W_t=U+t(Q-Q)$ using repeated sums. All these sets lie inside $U^+$.

If $h=f*\psi$ for any probability density $\psi$ including point masses, set
\[
 \begin{split}
    g(h)&=\max(1,\log\|h\|_\infty),\quad F_h=(h\circ h)/b,\\
    u_h(Y)&=h*\widetilde{\mu_Y}/\sqrt b,\quad
    \mathcal E_h(Y,Z)=\langle u_h(Y),u_h(Z)\rangle
      =\mathbb E_{y\in Y,z\in Z} F_h(y-z),\quad
    \sigma_h(Y)=\|u_h(Y)\|_2^2.
 \end{split}
\]
Here the random choices are independent and uniform. We have $1\le g(h)\le L$ and $0\le F_h\le e^{g(h)}$. Further convolution by any probability density commutes with the formation of $u_h(Y)$ and contracts its norm.

## 3. The score

Let $D=C_2L^2$ with $C_2$ a sufficiently large absolute constant. Define $\phi_g(z)=z/(1+z)+z/g$. Maximize
\[
       \log(|P|/|U|)-t+D\phi_{g(h)}(\log \sigma_h(P))                        \tag{4}
\]
over the smoothings just specified, $0\le t\le M$ and nonempty $P\subseteq W_t$ with $\sigma_h(P)\ge1$. Compactness and (3) give a maximizer. Fix it and write
\[
  g=g(h),\quad \sigma=\sigma_h(P),\quad z=\log\sigma,\quad
              s=\frac1{\phi'_g(z)}=\left(\frac1{(1+z)^2}+\frac1g\right)^{-1}.
\]
At $h=f$, $t=0$, $P=P_0$ the value in (4) exceeds $0.026D$ by (3) and the choice of $C_2$. Since $|P|\le2|U|$ and $0\le\phi_g(z)\le\min(2,2z)$, this implies
\[
  0.01\le z\le g,\qquad \tfrac12\le s\le\min((1+z)^2,g),\qquad
                \log(|U^+|/|P|)+t\le3D.                                      \tag{5}
\]
In particular $t<M$ for large $L$.

Here are consequences for the fixed $h$. Put $K_c=D/(1000\sqrt s)$. If $V\subseteq P$ has size at least $e^{-a}|P|$, $0\le a\le K_c$, then
\[
 \begin{split}
             \sigma_h(V)&\le \sigma e^{2sa/D},                                \tag{6}\\
        \mathcal E_h(V,P)&\ge(1-2s/D)\sigma.                                  \tag{7}
 \end{split}
\]
Indeed the increase in $\phi_g$ is at most $a/D$, while on $[z,z+2sa/D]$ the derivative is at least $0.9/s$ since $2sa/D\le(1+z)/500$. This gives (6). For $n=|P|>1$ remove one point $p$. The log size cost is at most $1/(n-1)$ so the remaining set has self-correlation at most $\sigma(1+4s/(D(n-1)))$. Subtract $(n-1)^2$ times this estimate from $n^2\sigma$. The true difference is $2n\mathcal E_h(\{p\},P)-F_h(0)$ and $F_h(0)\ge\sigma$ by contraction. This gives (7) for each point and hence for $V$. The case $n=1$ is immediate.

For $100\le K\le K_c$, set $v=10^{-4}sK/D$. There is **no** $Y\subseteq W_{t+1}$ with
\[
        |Y|\ge e^{K/2}|P|,\qquad \sigma_h(Y)\ge\sigma e^{-9v}.                \tag{8}
\]
In fact $v\le10^{-7}\sqrt s\le10^{-7}(1+z)$, so $9v<z$ and $\phi'_g\le2/s$ on $[z-9v,z]$. Using $Y$ and $t+1$ would improve (4) by at least $K/2-1-18Dv/s>0$.

## 4. Choosing the smoothing separately at each accuracy

Take $H=10^{16}$ and $r_i=H^i$ for $i\ge0$. Define
\[
   g_i=\min\{g(h'):\ h'=h*\mu_V,\ \varnothing\ne V\subseteq G,\
              \sigma_{h'}(P)\ge(1-10^{-20}/r_i)\sigma\}.                       \tag{9}
\]
There are finitely many choices and the singleton $\{0\}$ is allowed. Fix a minimizing $h_i$ at each index. The $g_i$ are nondecreasing and at most $g$. Also
\[
                          g_i\ge s/10.                                       \tag{10}
\]
To check this let $y=\log\sigma_{h_i}(P)$. By (9) and contraction, $z-2\cdot10^{-20}\le y\le z$. The score at $h_i$ compared with that at $h$ gives
\[
      \frac y{g_i}\le\frac zg+\frac{z-y}{(1+y)(1+z)}
          \le \frac zg+\frac{4\cdot10^{-20}}{(1+z)^2}.
\]
Use $y\ge z/2$ and $z\ge0.01$.

Let $m\ge1$ be the first index where $g_m\le H^4 g_{m-1}$, which must exist. Write
\[
      R=H^m,\qquad G_*=g_{m-1},\qquad J=H^4 G_* .
\]
We have
\[
       sR^4\le10J,\qquad G_*\le L,\qquad g_i\le J r_i/R\quad(0\le i\le m).       \tag{11}
\]
Indeed $G_*\ge H^{4(m-1)}s/10$ by (10). For $i<m$ use $g_i\le G_*H^{-4(m-1-i)}$ and for $i=m$ use the stopping condition.

## 5. Costs for the sampling rounds

First take a preliminary round with
\[
       K=K_c,\quad B=B_c=\delta D/J,\qquad \delta=10^{-100}.
\]
Use $h_0$ for this round. Then take rounds $i=0,\ldots,m$, using $h_i$ and
\[
       K=K_i=\frac{\kappa D}{s r_i},\qquad
       B=B_i=\frac{\delta D R}{J s r_i^3},\qquad \kappa=10^{-13}.               \tag{12}
\]
In every round put $v=10^{-4}sK/D$, so $v=10^{-7}\sqrt s$ in the preliminary round and $v=10^{-17}/r_i$ in round $i$. Denote the log maximum parameter in use by $j_*$, so $j_*=g_i$ or $g_0$ respectively. The last width is $T=K_m$. The input log width $C'$ is initially $3D$ and subsequently the preceding $K$.

The following estimates hold by fixing $C_2$ sufficiently large, independently of $L$.
\[
 \begin{split}
 &100\le T\le K\le K_c,\qquad K\le C',\qquad
           B\ge10^8 R,\qquad 10^{36}B j_*\le Kv,                              \tag{13}\\
 &\sum_{\text{rounds}}\big(10 B+10^4j_*(1+1/v)\big)\le10^{-9}T,               \tag{14}\\
 &\sum_{\text{rounds}}\frac{(C')^2}{B}\ll D G_*.                              \tag{15}
 \end{split}
\]
For the first line, $s\ge1/2$ and $sR^4\le10H^4 L$. Thus $T\gg C_2 L$ and $B_i\ge\delta D/(J s R^2)\gg C_2 R^2$, whereas $B_c\gg C_2 L\gg C_2R$. All implicit constants are absolute and may depend on $H,\delta,\kappa$. For the last inequality in (13) use $g_i\le J r_i/R$. In fact $B_i g_i\le\delta D/(s r_i^2)$, while $K_i v_i=10^{-30}D/(s r_i^2)$, and $B_c g_0\le\delta D$, $K_c v_c=10^{-10}D$.

For (14),
\[
     B_c/T=\delta sR/(\kappa J)\le10\delta/\kappa,\qquad
     B_i/T=\delta R^2/(\kappa J r_i^3)\le20\delta/(\kappa r_i^3).
\]
The remaining sum is $O(L R)$, and $LR/T=L sR^2/(\kappa D)\le 10H^4/(\kappa C_2)$.

For (15) the preliminary cost is $9DJ/\delta$. At $i=0$ the ratio is $DJ/(10^6\delta R)$, and at $i>0$ it is
\[
                   \frac{\kappa^2 H^2 D J}{\delta s}\,\frac{r_i}{R}.
\]
Sum the geometric series, using $s\ge1/2$ and $J=H^4G_*$.

## 6. Stability after changing the function

Consider any nonempty $S\subseteq P$ with $|S|\ge e^{-T/10^9}|P|$. For the current smoothing $h_i$ (take $i=0$ in the preliminary round) we claim
\[
                        \sigma_{h_i}(S)\ge\sigma e^{-v/2}.                     \tag{16}
\]
By (6)–(7) and $sT/D=\kappa/R$, the squared distance between $u_h(S)$ and $u_h(P)$ is at most $10^{-21}\sigma/R$. Indeed its ratio to $\sigma$ is at most $e^{2\cdot10^{-22}/R}-1+4s/D$, and $T$ is sufficiently large. Also $\sigma_h(S)\ge(1-4s/D)\sigma$ by (7).

Write $C$ for the convolution taking $h$ to $h_i$. The quadratic form $q(u)=\|u\|_2^2-\|Cu\|_2^2$ is nonnegative, so $q(u+w)\le2q(u)+2q(w)$ by the parallelogram law. Hence
\[
  q(u_h(S))\le 2 q(u_h(P))+2\|u_h(S)-u_h(P)\|_2^2
                      \le 3\cdot10^{-20}\sigma/r_i.
\]
This gives (16) since $v\ge10^{-17}/r_i$ and $1-e^{-v/2}\ge\min(1,v)/4$. This use of squared distance is important at the smallest accuracies.

## 7. Sampling and growth

Write $F=F_{h_i}$ within a round and again use $i=0$ for the preliminary round. We use [AH §4, (10)](AHproof.md) in the following form. For independent laws on $y,z$ with largest atoms $p_1,p_2$, if $\mathbb E F(y-z)^j\ge u^j$ for an integer $j\ge1$ and $u\ge1$, then for any $a>0$ there are sets $Y,Z$ inside their respective supports with
\[
 |Y|\ge e^{-j_*j}/(8p_1),\quad |Z|\ge e^{-j_*j}/(8p_2),\quad
                 \Pr_{Y,Z}[F(y-z)<u e^{-a}]\le 2e^{-ja}.                      \tag{17}
\]

At the start of a round we have a nonempty $X\subseteq Q$, a common set $W$, and $S_x\subseteq P$ for each $x\in X$, with
\[
  S_x+x\subseteq W,\qquad |W|\le e^{C'}|P|,\qquad |S_x|\ge e^{-c'}|P|.
\]
Initially take $X=Q$, $W=U^+$, $S_x=P$. This works by (5) and the choice of $Q$. Use as $c'$ the sum in (14) for preceding rounds, initially zero.

By (16), Jensen and (17) on two copies of $S_x$ with $u=\sigma e^{-v/2}$, $a=v/2$ and $j=\lceil30/v\rceil$, obtain $T_x,R_x\subseteq S_x$ with
\[
  |T_x|,|R_x|\ge e^{-c''}|P|,\quad c''=c'+10^4 j_*(1+1/v),\qquad
         \Pr_{T_x,R_x}[F(y-z)<w]\le10^{-4},\qquad w=\sigma e^{-v}.              \tag{18}
\]
Here $c''\le T/10^9$ by (14).

Take $n=\lceil10C'/B\rceil$ independent samples from $T_x$ and shift them by $x$. Call the tuple successful at $q\in W$ if at least half the entries $w'$ have $F(w'-q)\ge w$. Put $p_x(q)=\Pr_{y\in T_x}[F(y+x-q)\ge w]$. If $p_x(q)<e^{-4B}$, the success probability is at most $2^n e^{-2nB}\le e^{-nB}$. With probability at least $1/2$ both of the following hold.

* The tuple succeeds at at least $9/10$ of $R_x+x$.
* It succeeds at at most $e^{-c''}|P|/10$ points $q$ in $W$ with $p_x(q)<e^{-4B}$.

Indeed the expected failure fraction in the first test is at most $2\cdot10^{-4}$ by (18), and the expected count in the second is at most $e^{C'-nB}|P|$. Use Markov's inequality and $c''\le C'$.

There are at least $\tfrac12(e^{-c''}|P|)^n$ good tuples for each $x$, all in $W^n$. Hence a single tuple works for every $x$ in some $X'\subseteq X$ of size at least $\tfrac12 e^{-n(C'+c'')}|X|$. Fix $a\in X'$. Use the first property at $a$ and the second at $x$. For every $x\in X'$,
\[
               \Pr_{q\in R_a+a}[p_x(q)\ge e^{-4B}]\ge4/5.                       \tag{19}
\]

Take a uniform $x\in X'$ and then a uniform $y\in T_x$. Denote the law of $y+x$ by $\nu$ in point probabilities, and put
\[
           W'=\{b':\nu(b')\ge e^{-K}/|P|\},\qquad |W'|\le e^K|P|.
\]
For independent uniform $q\in R_a+a$ we claim
\[
           \Pr[y+x\notin W',\ F(y+x-q)\ge w]<e^{-10B}.                         \tag{20}
\]
Otherwise the law of $y+x-a$ conditioned on $y+x\notin W'$ has maximum atom at most $e^{10B-K}/|P|$ and is supported on $W_{t+1}$. It is independent of $q-a$, which is uniform on $R_a$. The conditional probability of passing the test is at least $e^{-10B}$. With $j=\lceil10B/v\rceil$ this gives moment norm at least $w e^{-10B/j}\ge\sigma e^{-2v}>1$. Apply (17) with $u=\sigma e^{-2v}$ and tolerance $v$. It gives $Y\subseteq W_{t+1}$ and $Z\subseteq R_a$ satisfying
\[
  |Y|\ge e^{K-10B-j_* j}|P|/8,\quad |Z|\ge e^{-c''-j_* j}|P|/8,\quad
       \mathcal E_{h_i}(Y,Z)\ge(1-2e^{-10B})\sigma e^{-3v}\ge\sigma e^{-4v}.
\]
The last inequality follows from $B\ge10^8 R$ and $v\ge10^{-17}/R$. By (13), $j_* j\le10^{-35}K+j_*$, and by (14), $10B+c''\le10^{-9}T$ and $10^4 j_*\le10^{-9}T$. Thus $|Y|\ge e^{K/2}|P|$ and $|Z|\ge e^{-10^{-6}K}|P|$. Contraction and (6) give
\[
      \sigma_{h_i}(Z)\le\sigma_h(Z)\le\sigma e^v .
\]
By Cauchy–Schwarz and contraction, $\sigma_h(Y)\ge \sigma_{h_i}(Y)\ge\sigma e^{-9v}$, contradicting (8). This proves (20).

Retain at least half of $X'$ by requiring that (20) conditional on $x$ have probability at most $2e^{-10B}$. By (19) each retained $x$ satisfies
\[
  \Pr_{y\in T_x}[y+x\in W']\ge(4/5)e^{-4B}-2e^{-10B}\ge e^{-5B}.
\]
The points counted here form the new $S_x$. We can therefore continue with $W'$, input log width $K$ and cost $c''+10B$. The log loss in shifts during the round is at most $O((C')^2/B)$ since $c''\le C'$ and $B\le C'$. By (15) the final sets satisfy
\[
  \log(|Q|/|X|)\ll D G_*,\quad |W|\le e^T|P|,\quad
        |S_x|\ge e^{-T/10^9}|P|,\quad S_x+x\subseteq W.                          \tag{21}
\]

## 8. Smoothing at the final accuracy

Use the original maximizing function $h$. Summing squares of incidence counts over $W$ gives
\[
       \mathbb E_{a,x\in X}|(S_a+a)\cap(S_x+x)|\ge e^{-2T}|P|.
\]
Each intersection has size at most $|P|$. Thus there are $a\in X$ and $Z\subseteq X$ of size at least $e^{-3T}|X|$ with $|I_x|\ge e^{-3T}|P|$ for $x\in Z$, where $I_x=(S_a+a)\cap(S_x+x)$. Put $\eta=sT/D=\kappa/R$. From (6)–(7),
\[
 \|u_h(I_x)-u_h(P+x)\|_2^2\le \sigma(\exp(6\eta)-1+4s/D)\le16\eta\sigma .
\]
The same holds for $P+a$. By the triangle inequality and equal norms,
\[
  \mathcal E_h(P+x,P+a)\ge(1-32\eta)\sigma\qquad(x\in Z),\qquad
                  \log(|Q|/|Z|)\ll D G_* .                                    \tag{22}
\]
The correlation as a function of $x-a$ has Fourier coefficients $|\widehat h|^2|\widehat{\mu_P}|^2/b\ge0$ of sum $\sigma$. Average (22) and take real parts. The sum on $|\widehat{\mu_Z}|<1/2$ is at most $64\eta\sigma$. By [AC §2.1](ACproof.md) in $Q$ with precision $\eta$ there is a regular Bohr set $V$ with
\[
  \operatorname{rank} V\le d+O(DG_*),\qquad
  \operatorname{rad} V\ge \rho (dL)^{-O(1)},\qquad
  |\widehat{\mu_V}|\ge1-\eta\quad\text{on }|\widehat{\mu_Z}|\ge1/2.
\]
Indeed $R$ is polynomially bounded in $L$ by (11). Parseval now gives
\[
      \sigma_{h*\mu_V}(P)\ge(1-70\eta)\sigma
                           \ge (1-10^{-20}/r_{m-1})\sigma
\]
since $70\kappa\le10^{-20}H$. By (9), $g(h*\mu_V)\ge G_*$. If $G_*>1$ this gives $\log\|h*\mu_V\|_\infty\ge G_*$. Otherwise use $\|h*\mu_V\|_\infty\ge\sigma_{h*\mu_V}(P)>e^{0.009}$. In either case $\|f*\mu_V\|_\infty\ge\|h*\mu_V\|_\infty$ since convolution with $\psi$ is averaging. Therefore $A$ has relative density at least $\lambda\alpha_*$ in some translate of $V$, where $\log\lambda\ge0.003G_*$, using $\beta\ge0.9995\alpha_*$. Only $V$ is used for the next step.

## 9. The full iteration

Start with the trivial character at radius $1/2$. At every increment, including the early ones in [AC §3](ACproof.md), the density grows by a factor bounded away from one. Its log increase pays for the added rank with multiplier $O(L^2)$. The sum of the log increases is at most $L$, so the rank is $O(L^3)$. Each step costs $O(\log(dL))$ in log inverse radius and there are $O(L)$ steps. Hence the log inverse radius is $O(L\log L)$. Before density can exceed one, the good count in AC must occur. By AC (3), both windows in that count have density at least $\exp(-O(L^4\log L))$. Undoing restrictions and translations proves (1).

Embed $[1,n]$ in the cyclic group of order $2n+1$. All midpoint equations among these representatives are integer equations. For a nonempty progression-free set the count in (1) is its cardinality, at most $n$. Thus $\log n\ll L^4\log L$ with $L$ comparable to $\log(2n/|E|)$. For $L\le\log n$ use $\log L\le\log\log n$ and solve. For $L>\log n$ the result is immediate. This proves (2). Finally Rankin's lower bound $r_{17}(n)\ge n\exp(-O((\log n)^{1/5}))$ and monotonicity in $k$ give the stated comparison. $\square$
