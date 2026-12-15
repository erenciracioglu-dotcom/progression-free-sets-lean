# A change of width for three and four terms

**Result.** For each row of this table there is a constant $C>0$ so that every integer $N\ge1$ satisfies
\[
 N(\ln N)^{1/4}\exp\!\left(-2\sqrt{2\ln(1/\lambda)}\sqrt{\ln N}\right)\le C r_k(N).
\]
Here $r_k(N)$ is the maximum size of a subset of $\{1,\ldots,N\}$ avoiding all nonconstant $k$-term arithmetic progressions.

| $k$ | $\lambda$ | natural-log coefficient | coefficient in $2^{-C_2\sqrt{\log_2 N}}$ |
|---|---:|---:|---:|
| 3 | $140143/250000=0.560572$ | 2.151831941365 | 2.584613564716 |
| 4 | $113479/200000=0.567395$ | 2.129224401084 | 2.557459141477 |

**Status.** Written proof using the earlier lemmas in this folder and finite inequalities checked twice. The coefficients are rounded. No external review, priority claim, asymptotic formula or ratio theorem is implied.

The starting points are the tower of [Elsholtz–Roth](https://arxiv.org/abs/2611.40206) and the auxiliary region of [LaVerdi](https://raw.githubusercontent.com/alexanderlvdi/baku-verified-results/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857/PROOF_COMPLETE.md). The modifications use the signed state of [R3proof.md](R3proof.md) for three terms, the unequal windows of [AtowerProof.md](AtowerProof.md) and the state of [A4proof.md](A4proof.md) for four terms, and the separating score of [Pproof.md](Pproof.md) for both. Giving up a little width at the beginning of the second half of the auxiliary chart allows a larger copied region throughout the first half. The optimum need not match the widths on the two sides of the change.

## 1. Exact rules

Use the grid $n=240000$, $m=60000$, real coordinates scaled to period $n$, bins $[i,i+1)$. Use exactly the **main** rules of R3proof §1 for three terms and Qproof.md for four terms, in the latter case as specified by A4proof §1 with this $n$. Initial dimensions zero and one are unchanged. Only the auxiliary rules at dimension $d\ge2$ change. Here are the data, with the state $\gamma$ expressed in scaled units ($n$ times the normalized state).

| $k$ | $U(v)$ | $\gamma(v)$ | ordered vertices $(v_j,a_j)$ |
|---|---|---|---|
| 3 | $40896+1163v/1000$ | $31728-11v/500$ | $(30000,50800),(33000,54600),(36000,57800),(38400,60000)$ |
| 4 | $38976+1137v/1000$ | $31560+79v/1000$ | $(30000,54800),(33000,59000),(43500,70600),(52800,80000)$ |

On $0\le w<30000$ let $A(w)=60000$. On $[30000,60000)$ linearly interpolate these vertices, staying constant after the last one. In particular $A$ has a downward jump at $30000$. Set
\[
 D(w)=\max_j\frac{2a_j w}{v_j+w}.
\]

* For a high level $w$ in bin $60000\le i<180000$, use the high rule with cut $\lceil U(i+1-120000)\rceil$ and state $\gamma(i+1-120000)$. Thus the preceding point $(x',t)$ belongs to that main set and $t$ is at least the cut.
* In a low bin $0\le i<60000$ take $u=\lfloor U(i)\rfloor$, $l=\max(0,\lceil U(i+1)\rceil-\lfloor A(i)\rfloor)$ and width $a=u-l$. Use $[l,u)$ and its translate by $120000$ for three terms. For four terms inset the second interval by $\max(0,\lceil(4a-n)/6\rceil)$ on both sides before translating. At $\tau=t\bmod 120000<60000$ require $(x',\tau)$ in the preceding main set with state $\gamma(i)$. At $\tau\ge60000$ use $x'$ in the auxiliary set two dimensions down. The widths are positive, at most $60000$ or $80000$ respectively, and $u<120000$. These bounds follow at once from $A(i)\ge50800$, $U(i)\ge38976$, the slopes of $U$ and the endpoint values.
* For $i<30000$ copy the first-window points with
\[
 l\le t<\min(60000,u,u-4-\lceil D(i+1)\rceil)
\]
by increasing $w$ by $120000$. Use the union of the high, low and copied parts. Copies are disjoint from the high part by its cut. There are no other levels.

## 2. Proof of the score condition

The main mixed exclusion and main score in each case follow from the respective earlier inductions given the preceding auxiliary scores. To close the induction, use the notation $H,L,N',S=L\cup N'$ of Pproof. At points of $S$ put $\omega=w\bmod120000$ and $\delta=U(\omega)-\tau$. We have $0<\delta\le A(\omega)$, since the jump is at a bin boundary and $A$ is nondecreasing on each bin. At copied points $\omega<30000$, $t=\tau<60000$ and $\delta>4+D(\omega)$.

The two high neighbors of a chart midpoint are impossible in each case. Indeed the argument in Pproof §2 gives a forbidden wrapped triple in the preceding main family. The scaled states stay in $[19200,48000]$. The sum of the two high arguments of $\gamma$ minus twice the low argument is in $(0,4]$ by rounding the actual levels in a wrapped triple. For three terms the absolute state defect is thus at most $4\cdot11/500<1$ as required by R3proof §2. For four terms the defect is nonnegative as required by condition (M) in A4proof.

For integer $0\le h\le30000$ take
\[
 c_h=\max_j (a_j-h)/v_j,\qquad L_h(w)=h+c_hw,\qquad
 P=\sum_{h=0}^{30000}B^h\max(\delta-L_h(\omega),0)
\]
on $S$, zero on $H$, with $B\ge10^{10}$. The following checks suffice for every use of the score in Pproof §2.

1. Each slope is positive. Each $L_h$ dominates $A$ on the second half, by interpolation at the four vertices and monotonicity beyond the last one. On $[0,30000]$ it is at least $a_1w/30000$, which is at least $3w/2$. Thus $P>0$ implies $\omega<30000$ and $\tau<U(0)<60000$ because the slope of $U$ is below $3/2$. At such a midpoint in an all-chart triple, $\delta\le60000$ as required to rule out a folded wrap. Hence the chart coordinates form an ordinary midpoint and each summand is convex there.
2. In the mixed $L,S,H$ case the middle has $\omega\ge30000$, so $P$ vanishes there. In the $N',S,H$ case the representative argument in Pproof applies verbatim, giving $2\delta_y\le\delta_x$ for the middle $y$ and the copy $x$. In particular $t_z=2\tau_y-t_x$ for the high point $z$, since $U(60000)<120000$ and $t_x<60000$.
3. Take $h=\lceil\delta_x/2\rceil$. For every vertex,
\[
 \delta_x-\left(h+(a_j-h)\omega_x/v_j\right)
 \ \ge\ \tfrac12(1+\omega_x/v_j)
        \left(\delta_x-\frac{2a_j\omega_x}{v_j+\omega_x}\right)-1>1 .
\]
Indeed $\omega_x<v_j$ and the rounding increases the line by at most one. Hence $P_x\ge B^h$ while $P_y\le30001\cdot80000 B^{h-1}$, giving $P_x-2P_y\ge1$.

After trimming, combine with the second score $Q$ and the preceding-bin scores exactly as in Pproof §2. This gives the required midpoint defect for three terms. In particular the equal folded windows have length at most $60000$, so the ordinary midpoint argument of R3proof §3 applies within a fixed folded bin. For four terms use the sum of the two consecutive midpoint defects and the unequal-window lemma at the last step. This proves the potentials in all dimensions.

## 3. Integer computations

Use the operators in R3proof §4 and A4proof §3 respectively, with the auxiliary rows above. Each has 124801 low entries, 216001 high entries and two auxiliary entries. Take 26 iterations of $v\gets\lfloor16 Mv/9\rfloor$ from the all-$10^7$ vector. With $\rho_3=538150/960000$ and $\rho_4=544700/960000$ verify $Mv>\rho_k v$ in every coordinate. Minimum slacks in $960000Mv-960000\rho_k v$ after clearing the row denominators $n,n,1,n^2$ are as follows.

| $k$ | low | high | preceding auxiliary | current auxiliary |
|---|---:|---:|---:|---:|
| 3 | 227741280000 | 302017920000 | 9295000 | 302497035902400000 |
| 4 | 328383360000 | 192142080000 | 10537100 | 330429008142720000 |

~~~text
python -I Sright.py
build.bat Sresidue.cpp
Sresidue.exe
python -I Tright.py
python -I Tseven.py
~~~

Sright and Tright use arbitrary-precision Python and the segment containing the input bin. Sresidue and Tseven use the lower envelope of the three extended lines and the cap after the jump. These agree because the three slopes decrease in each profile. They also use the residue-class method, with independent endpoint arithmetic. All fixed-width input entries are bounded by $3\cdot10^7$. Row sums before scaling have at most $n$ summands even including the copy. Thus $960000 n\cdot3\cdot10^7<2^{63}$ and $4n^2\cdot3\cdot10^7<2^{63}$ bound both row comparisons and the unscaled auxiliary total as in Qproof. Larger scalar comparisons use Python integers or cancel $960000$ against $n^2$ before multiplication. The complete trial and scaled image SHA-256 digests match in each pair.

* Three terms, Sright.log and Svector.bin from Sresidue.cpp, give `551aae88ec1b07dff93c389844e2125082d72832738a16433ecf637404df721f`.
* Four terms, Tright.log and Tseven.log, give `2553750b50f4239382ec05730aa1eab969dc3a870eef05d54ffbf2ade2e61ce3`.

## 4. Transfer

The initial height-three profiles are positive as before, in particular since high bins near $60000$ have negative cut. Comparison with the trial and positivity of $M$ in the sense of preserving nonnegativity yield auxiliary volumes $\gg\rho_k^d$. Trim $10^{-7}$ from each end of each unit bin. We have $\rho_k(1-2\cdot10^{-7})>\mu_k>\lambda$ with $\mu_3=0.5605725$, $\mu_4=0.5673955$. Therefore in a fixed dimension $D>0$ and every base $b=2400000000000s$ with $s$ a positive integer one has at least $(\mu_k b)^D$ allowed words. Repeating the block and selecting one score interval gives at least
\[
 \frac{(\mu_k b)^{Dq}}{1+8qb^2R}
\]
points in $[1,b^{Dq}]$ for every repetition count $q$, with a block-dependent constant $R$. The first power of $b$ failing to divide the doubled progression step enforces the score gap as in [RFormal.md](RFormal.md) and [Qproof.md](Qproof.md). Applying the last paragraph of RFormal.md with $\mu_k,\lambda$ gives the displayed bounds. $\square$


## 5. Formal statements

Lean 4.36 with Mathlib checks **DropThree.progression_free** in SFinal.lean and **DropFour.progression_free** in TFinal.lean. Each final theorem prints dependencies propext, Classical.choice, Quot.sound and one native_decide axiom for Num.test_true. The latter trusts the compiler and runtime for the Boolean inequality in SCert.lean or TCert.lean. All other reasoning, including lifting that inequality to a lower bound for all positive integers, is formalized. The separate Python and C++ computations above are cross-checks, with no role in the formal proofs.

~~~text
python -I Sreplay.py --clean --numbers
python -I Treplay.py --clean --numbers
~~~

The scripts copy just the source files and Windows build scripts into newly created directories, then use leancheck.bat and Dcompile.bat with the existing local Mathlib installation. Each script checks import order and printed dependencies, and runs both independent numerical checks in the original directory after the fresh build. STmake.py was used only for initial drafts of common code. It omits subsequent proof changes and should be left out of a replay.

