# Comparison of length three with every length from 17 onwards

**Proved with a Lean certificate.** Write $r_k(N)$ for the largest cardinality of a subset of $[1,N]$ with no arithmetic progression of length $k$ and positive common difference. For any $N\ge100$ with $(\log N)^{1/40}\ge10^{1050}$ and any integer $k\ge17$,
\[
     \exp\left(10^{-1039}\left(\frac{\log N}{\log\log N}\right)^{1/4}\right)
                   r_3(N)\ \le\ r_k(N).                                          \tag{1}
\]
In particular $r_3(N)/r_{k(N)}(N)\to0$ whenever $k(N)\ge17$ eventually. All logs are natural.

The threshold and numerical constant are deliberately conservative. The comparison follows from [AIproof.md](AIproof.md) and the classical lower bound of Rankin. The lower-bound proof below is included to specify the formalization and constants. No novelty is attributed to the recursion. For sharper lower bounds see [O'Bryant](https://arxiv.org/abs/0811.3057). This comparison leaves the consecutive-length problem open.

## 1. Finite differences

Call a length-$k$ integer sequence $u$ of degree at most $d$ if $\Delta^d u$ is constant, where $(\Delta u)_i=u_{i+1}-u_i$ and only differences within the given sequence are used. Equivalently $\Delta^{d+1}u=0$. The notation allows constants and repetitions.

If $\Delta^d u=a$ and $\Delta^e v=b$ are constant, then
\[
                     \Delta^{d+e}(uv)=\binom{d+e}{d}ab.
\]
With one index zero this follows by pulling out a constant. Otherwise apply $\Delta(uv)_i=(\Delta u)_i v_{i+1}+u_i(\Delta v)_i$ and use induction and Pascal's identity. The Lean proof needs only that the coefficient is positive and depends just on the indices.

Suppose $k>2d$, each coordinate of $x_i$ has degree at most $d$ and the squared lengths $\sum_t x_{i,t}^2$ are constant. Then the vectors $x_i$ are constant. Indeed, if $d>0$, applying $\Delta^{2d}$ gives a positive coefficient times
\[
                         \sum_t(\Delta^d x_{\cdot,t})^2=0.
\]
There is at least one such difference. All the indicated squares vanish, so the degree can be reduced by one. At degree zero the conclusion holds by definition.

## 2. A digit step

Call a set safe at degree $d$ if every length-$k$ sequence of degree at most $d$ with entries in the set is constant. Let $A\subseteq\{0,\ldots,M-1\}$ be safe at degree $2d$, with $M>0$. Choose $n,m,B$ with $nm^2\le M$, $2^{d+1}m\le B$, $k>2d$. Take all $m^n$ words $w$ of length $n$ over $\{0,\ldots,m-1\}$. Some $c$ has
\[
    \#\{w:\ c-\|w\|^2\in A\}\ \ge\ \frac{m^n|A|}{2M}.                            \tag{2}
\]
Indeed the values $\|w\|^2+a$ of all pairs $(w,a)$ lie among $0,\ldots,2M-1$ and a fixed word appears at most once in any fibre.

Encode the selected words as $\sum_{t=0}^{n-1}w_t B^t$. The map is injective and its image lies in $[0,B^n)$. If a sequence of codes has degree at most $d$, apply $\Delta^{d+1}$ at any allowed position. The resulting lowest digit difference is divisible by $B$, and has absolute value strictly below $2^{d+1}m\le B$. It is zero. Divide by $B$ and repeat to see that every coordinate sequence has degree at most $d$. By §1 the squared lengths have degree at most $2d$. Their complements in $c$ lie in $A$, so are constant. By §1 again all words coincide. This proves safety at degree $d$ for the codes.

## 3. Recursion and intervals

For integers $d,j,w,t$ with $2^jd<k$ and $2^jd+1\le w\le t$ put
\[
   M_j=2^{8t^{j+1}},\qquad C_j=2^{(8+j(8w+1))t}.
\]
There is a safe set at degree $d$ in $[0,M_j)$ of size at least $M_j/C_j$. At $j=0$ a singleton suffices. For $j+1$ use stage $j$ with degree $2d$, then use §2 with $n=8t,\ B=2^{t^{j+1}},\ m=B/2^w$. These are integers since $t^{j+1}\ge w$. We have $2^{d+1}m\le B$, $B^n=M_{j+1}$ and $nm^2\le M_j$ since $8t\le2^{3+t}$ and $3+t+2t^{j+1}\le8t^{j+1}$. The loss factor in passage from $C_j$ to $C_{j+1}$ is at most $2(2^w)^{8t}\le2^{(8w+1)t}$, by (2).

Now use $d=1,\ w=2^j+1$ and translate by one. This gives a progression-free subset of $[1,M_j]$. For $1\le N\le M_j$, partition the latter interval into consecutive pieces of size at most $N$. There are at most $2M_j/N$ pieces. Hence
\[
           N\ \le\ 2C_j r_k(N)\qquad (k>2^j,\ t\ge2^j+1,\ N\le M_j).             \tag{3}
\]
In particular, with $\ell_j=8+j(8(2^j+1)+1)$ we obtain
\[
    N\ \le\ \exp\big(1+\ell_j(2^j+2+(\log N)^{1/(j+1)})\big) r_k(N)              \tag{4}
\]
for every $N\ge1$ and $k>2^j$. Choose $t=2^j+1+\lceil(\log N)^{1/(j+1)}\rceil$ and use $1/2\le\log2\le1$.

## 4. The quotient

Set $x=(\log N)^{1/40}$ and $Q=(\log N/\log\log N)^{1/4}$. For $x\ge10^{1050}$, $\log\log N=40\log x\le x^4$, so $Q\ge x^9\ge10^{1050}x^8$. At $j=4$ in (4) we have $\ell_4=556$ and $(\log N)^{1/5}=x^8$. Combine with [the explicit interval bound](AIDocs.md) to obtain
\[
     \log(r_3(N)/r_k(N))
          \le 1-10^{-1038}Q+1+556(18+x^8)
          \le -10^{-1039}Q.
\]
This proves (1). In fact the reciprocal of the left exponential factor in (1) is at most $1/x$ in this range, which suffices for the limit. $\square$

## 5. Verification

* [WBase.lean](WBase.lean) defines `Erdos142.APFree` and `Erdos142.r` with the full interval $[1,N]$ and positive differences. The earlier file was reused without edits.
* [AJDiff](AJDiff.lean), [AJMultiply](AJMultiply.lean) and [AJNorm](AJNorm.lean) give the finite-difference proof and rigidity of vectors of constant squared length. [AJDigits](AJDigits.lean), [AJShell](AJShell.lean) and [AJCount](AJCount.lean) verify the digit step, including injectivity, absence of carries and (2).
* [AJGrid](AJGrid.lean), [AJCard](AJCard.lean) and [AJRoots](AJRoots.lean) prove (3) and (4). The latter is `RankinAP.real_rankin`. [AJRates](AJRates.lean) links the interval upper bound with the exact definition of $r_3$.
* [AJRatio](AJRatio.lean) proves `RankinAP.gap`, `gap_eventually`, `ratio` and `fixed`. The theorem `ratio` quantifies over functions of $N$ and assumes only eventual membership in the specified range. All four theorems and both upper bounds, as well as (4), report only propext, Classical.choice and Quot.sound.

Use `python -I AJreplay.py --export --jobs 5` here. On another machine use the matching Lean 4.36.0 and Mathlib and run `lake env python -I /path/to/AJreplay.py --lake --export`. The original WBase header has a comment disclaiming proof shortcuts. The token scan ignores that single sentence after checking it is in the opening comment. The script copies and compiles all original source bytes. No checker is given a substitute definition of $r_k$.

The independent [finite test](AJcheck.py), run with `python -I AJcheck.py`, uses Lagrange interpolation in place of the finite-difference argument. In [31 cases](AJcheck.log) at degrees one and two, it checked every one of 589,368 nonconstant initial tuples over 1,189 fibres, including a two-stage example. All 236 nonsingleton fibres with $k=2d+1$ admitted nonconstant sequences at $k-1$. If carries are allowed, the binary weight-two sphere in dimension four gives the forbidden $(3,6,9)$ at degree one and $k=3$ as expected. These finite tests supplement the proof for general parameters.

The [clean replay](AJverify.log) in [AJclean_20261215_025731_512865](AJclean_20261215_025731_512865) built 163 modules, 14,731 lines, 157 axiom lists and no warnings. The [manifest](AJclean_20261215_025731_512865/sources.sha256) has SHA-256 `30e32956dd0c84107cff0b3b8507eed775379ec699f3ce9a3f3558335989c468`. The 236,010,245-byte export has SHA-256 `7bf19e9388469647deea78be89c26b3e479581d897eeb7042f992deed266c616`. The default kernel, the paranoid checker and [Lean4Lean](AJclean_20261215_025731_512865/lean4lean.log) accepted the export with 35,697 declarations checked by Lean4Lean. The full run took 456.7 seconds.

