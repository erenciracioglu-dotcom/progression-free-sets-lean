# Testing inside the two smaller sets

**Theorem.** Let $E$ be a nonempty subset of density $\alpha$ of a finite abelian group of odd order $N$. Put $L=\max(2,\log(2/\alpha))$. There are at least
\[
                 N^2\exp\left(-C L^5(\log L)^4\right)                       \tag{1}
\]
ordered triples from $E$ with $x+y=2z$, including those with $x=y=z$. In particular, as $n\to\infty$,
\[
                  r_3(n)\ll n\exp\left(-c\left(\frac{\log n}
                       {(\log\log n)^4}\right)^{1/5}\right).                \tag{2}
\]
All constants are absolute. This is a written proof with [complete verification in Lean and Lean4Lean](AGDocs.md). I make no priority claim. The proof of the earlier power $3/16$ has a separate [Lean verification](AFDocs.md).

The starting point is [AFproof](AFproof.md). That argument holds a sampled set fixed and tests it against the entire opposite set. Here we hold the **test points** fixed and allow the sampled sets to vary with the shifts. The domains in which we must count exceptions then shrink at every level. This permits a geometric decrease of the sampling parameter all the way down to a constant. To do this for order $\log L$ levels we need the bad fraction to increase by a factor very close to one.

## 1. A rectangle with a small relative loss

Use bad edges in $P\times R$ for two nonempty finite sets. Fix $P'\subseteq P$, $R'\subseteq R$. Let $0<\delta\le10^{-3}$, $0<\theta\le10^{-3}$, $B\ge1$, and let
\[
                         m\ge\frac{10B}{\delta^2\theta}.
\]
Suppose two independent uniform lists with replacement, one of length $m$ from each set, have probability at least $e^{-2mB}$ of the following joint event.

* At most a $2\delta$ fraction of each list falls outside the respective primed set.
* At most $(1+\delta)\theta$ of the $m^2$ pairs of positions give bad edges.

Then there are nonempty $U\subseteq P'$, $V\subseteq R'$ with
\[
           |U|/|P|,\ |V|/|R|\ge e^{-200B/\delta},
   \qquad \Pr_{y\in U,z\in V}[\text{bad}]\le (1+20\delta)\theta.             \tag{3}
\]

**Proof.** Refine the product argument in [AFrectangle](AFrectangle.md). Put
\[
 D(y,z)=1_{\rm bad}(y,z)+(1+50\delta)\theta(1_{y\notin P'}+1_{z\notin R'}),
 \qquad h=B/(m\delta\theta),\qquad k(y,z)=e^{-hD(y,z)}.
\]
Here $D\le2$ and $h\le\delta/10$, so $k\le 1-(1-\delta)hD$ by $e^{-u}\le1-u+u^2$ for $0\le u\le1$. On the given event the empirical mean of $D$ is at most $(1+6\delta)\theta$. Thus
\[
 \mathbb E_{\mathbf y,\mathbf z}\prod_{i,j}k(y_i,z_j)
       \ge \exp(-(1+8\delta)mB/\delta).                                    \tag{4}
\]

Suppose (3) fails. For any $f:R\to[0,1]$ of mean $p\ge e^{-100 B/\delta}$, fewer than $e^{-100 B/\delta}|P|$ rows can satisfy
\[
                 \mathbb E_z f(z)D(y,z)\le (1+20\delta)\theta p.             \tag{5}
\]
Indeed, let $U$ be the set of those rows. All are in $P'$. If $U$ is large enough, (5) implies that the weight on $R'$ is at least a fraction $30\delta/(1+50\delta)>\delta$ of the total. Deleting $R\setminus R'$ cannot increase the average loss on any such row, because the deleted losses are all at least $(1+50\delta)\theta$. Thus after normalizing on $R'$ the mean bad fraction against the uniform set $U$ is at most $(1+20\delta)\theta$. Every atom has mass at most $e^{100B/\delta}/(\delta|R|)$. Select the $\max(1,\lfloor\delta e^{-100B/\delta}|R|\rfloor)$ columns in its support with smallest average bad fraction. Their uniform average is no larger, since a probability vector of maximum atom at most $1/j$ has average loss at least the average of the $j$ smallest losses. If the floor is zero just take the best column. The resulting size is at least $e^{-200B/\delta}|R|$, contradicting failure of (3).

Outside (5), the new mean $\mathbb E_z f(z)k(y,z)$ is at most $p\exp(-(1+18\delta)h\theta)$. For the exceptional rows it is at most $p$. Consequently for every $f$, using the trivial bound for $p<e^{-100B/\delta}$,
\[
 \mathbb E_y(\mathbb E_z f(z)k(y,z))^m
          \le e^{-(1+17\delta)B/\delta}p^m + e^{-100mB/\delta}.
\]
For the coefficient use $e^{-(1+18\delta)B/\delta}+e^{-100B/\delta}
\le e^{-(1+17\delta)B/\delta}$, since $B\ge1$. Iterate by multiplying $f$ by the next factor $k(y,\cdot)$, beginning with the constant $1$. Conditional independence of the $m$ columns gives an upper bound $e^{-(1+17\delta)mB/\delta}+2e^{-100mB/\delta}$ for the left hand side of (4). This is smaller than its lower bound, proving the assertion. $\square$

## 2. Parameters for one density increment

We may increase the minimum value of $L$ to an absolute constant, absorbing it in (1). We use [ACproof](ACproof.md) §§1–4 up to the initial self-correlation, as in AF §2. In the absence of an early increment or sufficiently many triples we have the following data.

* A localized set $A$ of relative density $\beta\ge0.9995\alpha_*$ on a regular window of ambient density $b$, where $\alpha_*\ge\alpha$ is the current density. We write $F=b(\mu_A\circ\mu_A)$ with mean-one densities. It is even, $0\le F\le e^L$, and
\[
             \mathcal E(Y,M)=\mathbb E_{y\in Y,z\in M}F(y-z).
\]
* A regular Bohr set $D$ with the old rank $d\ge1$, radius at least the old radius times $(c_0/d)^{O(1)}$, and a nonempty $P\subseteq D$ with $\log(|D|/|P|)=O(L^2)$ and $\mathcal E(P,P)\ge1.03$. Write $D^+=D_{1+h_0}$ with $h_0=c_1/d$ as in AC. We have $|D^+|\le2|D|$. Choose regular $Q=D_\rho$ with $h_0/(2000L^2)\le\rho\le h_0/(1000L^2)$.

Stage $s$ starts with $P_s$ satisfying $\sigma=\mathcal E(P_s,P_s)\ge1.03\cdot2^{s-1}$, starting with $P_1=P$. Thus $s\le3L$. Use
\[
  J=C_1 L^2,\qquad \delta=10^{-8}/\log L,\qquad r=\frac{L\delta}{s},
               \qquad B_0=\delta r.
\]
We will maintain $|D^+|/|T|,|D^+|/|M|\le e^J$ for both sets at the beginning of each round, with an absolute sufficiently large $C_1$.

For $B_0\ge1$ take $B_i=2^{-i} B_0$, ending at the first index $\ell$ with $1\le B_\ell<2$. Put
\[
          K_i=20J\sqrt{B_i/B_0},\qquad
          \theta_i=10^{-6}\delta^2(1+20\delta)^i\quad(0\le i\le\ell+1).
\]
Since $\ell+1\le3\log L$, all the $\theta_i$ are at most $10^{-5}\delta^2$.

Initialize with $T,M\subseteq P_s$ and threshold $w=(1-10^{-4})\sigma$ by the weighted sifting of [ADproof](ADproof.md) §2 with moment length $O(1+\log(1/\theta_0))$ and moment lower bound $\sigma$ in norm. This gives bad fraction at most $\theta_0$ for the bad edges $F(y-z)< w$ and costs $O(L(1+\log(1/\theta_0)))$ in the log size of each set. A round will always start with this bound on the bad fraction, and $w\ge0.995\sigma$ by the accounting below. We write $S=\{u:F(u)\ge w\}$.

For $B_0<1$ initialize with constant bad fraction at most $10^{-8}$, costing $O(L)$, and proceed directly to the terminal step in §5.


## 3. The smaller exceptional domains

Throughout a round $T,M,S,w$ stay fixed. Level $i$ has a nonempty set $X\subseteq Q$ and sources $P_x\subseteq T,R_x\subseteq M$ for each $x\in X$. Their bad fraction is at most $\theta_i$. Two fixed sets $W_1,W_2$ contain respectively $P_x+x,R_x+x$ for all $x$. The size bounds are
\[
  |P_x|\ge e^{-c_i}|T|,\quad |R_x|\ge e^{-c_i}|M|,\qquad
  |W_1|\le e^{C_i}|T|,\quad |W_2|\le e^{C_i}|M|,
\]
where $c_i=200\sum_{j<i}B_j/\delta\le400r$, $C_0=J$ and $C_i=K_{i-1}$ for $i>0$. Initially $X=Q$, $P_x=T,R_x=M$ and $W_1=W_2=D^+$. All containment statements involving $D^+$ are justified at the end.

Write $B=B_i,K=K_i,\theta=\theta_i,C=C_i,c=c_i$. Take
\[
          m=\left\lceil 100(C+c)/B + 10B/(\delta^2\theta)\right\rceil.         \tag{6}
\]
For a given $x$, take independent uniform lists $\mathbf y,\mathbf z$ of length $m$ from $P_x,R_x$. For $(p,q)\in W_1\times W_2$ the event tested is
\[
 \begin{array}{l}
 \#\{j,k:y_j-z_k\notin S\}\le(1+\delta)\theta m^2,\\
 \#\{j:y_j+x-q\in S\}\ge (1-\delta)m,\\
 \#\{k:p-(z_k+x)\in S\}\ge (1-\delta)m.
 \end{array}                                                                 \tag{7}
\]
A test pair is rare for $x$ if the probability of (7) is below $e^{-mB}$. This uses the varying sources associated with $x$.

We select lists with three properties. The first line of (7) must hold. The mean over the first list of the bad fraction against $R_x$ must be at most $\delta/10$, and the mean over the second list of the bad fraction against $P_x$ must satisfy the same bound. Finally, at most $e^{-2c}|T||M|/8$ rare pairs may pass (7). Together these properties have probability at least $\delta/2$. Indeed the first holds with probability at least $\delta/(1+\delta)$ by Markov. The two means fail with total probability at most $20\theta/\delta$, again by Markov. The expected count of passing rare pairs is at most $|W_1||W_2|e^{-mB}$, so the probability of failure of the last property is at most $8\exp(2C+2c-mB)<\delta/10$ by (6).

Count common images $(\mathbf y+x,\mathbf z+x)$ of the selected lists. On some $X'\subseteq X$ the same pair of images occurs for every $x\in X'$, with
\[
                  |X'|\ge (\delta/2)e^{-2m(C+c)}|X|.                          \tag{8}
\]
Choose any anchor $a\in X'$. The fixed test sets are now $P_a+a$ and $R_a+a$. Since the images are identical, the anchor mean conditions ensure that at most $1/10$ of each of these sets can fail the relevant marginal test in (7), for the selected lists of **every** $x\in X'$. The matrix condition also holds. At most $1/8$ of these pairs can be rare for $x$ and pass, by the last property for $x$ and the size lower bounds for $P_a,R_a$. We conclude that for every $x\in X'$ at least half the pairs in
\[
                                (P_a+a)\times(R_a+a)
\]
have probability at least $e^{-mB}$ of (7) with fresh independent lists from $P_x,R_x$.

In particular, no translation of a test set beyond $W_1\times W_2$ has been used in (7). The guarantee would be different if the fresh lists were required to come from the same two sources for every $x$.

## 4. Either growth or another level

Take $x$ uniformly in $X'$, then $y,z$ independently and uniformly in $P_x,R_x$. Let $w_1,w_2$ be the laws of $y+x,z+x$. Define
\[
       W'_1=\{t:w_1(t)\ge e^{-K}/|T|\},\qquad
       W'_2=\{t:w_2(t)\ge e^{-K}/|M|\}.
\]
They have sizes at most $e^K|T|,e^K|M|$. Independently of $x,y,z$ choose $p,q$ uniformly in $P_a+a,R_a+a$. Test
\[
       \Pr[y+x\notin W'_1,\ y+x-q\in S],\qquad
       \Pr[z+x\notin W'_2,\ p-(z+x)\in S].                                    \tag{9}
\]

### Growth

Suppose the first probability is at least $\eta=e^{-100B/\delta}$. Use the law of $y+x-a$ conditioned on $y+x\notin W'_1$ and the independent uniform law on $R_a$. Their success probability is at least $\eta$. Every atom of the first law is at most $e^{-K}/(\eta |T|)$. All points in its support come from $T$ by adding one member of $Q-Q$. The second set has size at least $e^{-c}|M|$. The independence here follows because the test set is fixed once $a$ is chosen.

Take
\[
           v=10^{-3}\sqrt{B/B_0},\qquad
           j=\left\lceil C_2\sqrt{r B/\delta}\right\rceil.
\]
With a sufficiently large absolute $C_2$ we have $jv\ge100B/\delta$ and $2e^{-jv}\le\theta_0/10$. Thus the $j$-th moment norm of $F$ for the difference of these variables is at least $\eta^{1/j}w\ge(1-v)w>1$. Apply weighted sifting as in AF §4, taking threshold $(1-v)^2w$. Both retained masses are at least $\exp(-O(Lj))$, and the bad fraction is at most $\theta_0/10$. The second retained law is uniform. For the first, take the $\max(1,\lfloor 1/p_{\max}\rfloor)$ points of smallest average bad fraction against that uniform law, with $p_{\max}$ the maximum atom after restriction. This cannot increase the bad fraction. The resulting $T_{\rm new},M_{\rm new}$ meet the starting conditions for another round. In particular
\[
 \begin{split}
 \log|T_{\rm new}|&\ge\log |T|+K-O(Lj),\\
 \log|M_{\rm new}|&\ge\log |M|-O(Lj).                                         \tag{10}
 \end{split}
\]
Here $B/\delta\le r$, $c\le400r$, and $r\le L$, so all losses have been absorbed. If the second probability in (9) is at least $\eta$, interchange the two sets in the argument, using the evenness of $F$. End the round whenever growth occurs.

### Further compression

Suppose both probabilities in (9) are less than $\eta$. At least half the $x\in X'$ give both conditional probabilities at most $e^{-80B/\delta}$. For each such $x$, on more than $3/4$ of the test pairs the two remaining probabilities, each now over just one point from its corresponding source, are at most $e^{-50B/\delta}$. This uses Markov twice. Choose one test pair which also has the conclusion of §3.

The probability that at least $\delta m$ entries on the first list both hit the test and land outside $W'_1$ after shifting is at most $2^m e^{-50mB}$. Similarly for the second list. Thus with probability at least
\[
                        e^{-mB}-2\cdot 2^m e^{-50mB}\ge e^{-2mB},
\]
the matrix condition holds and all but $2\delta m$ entries of each list land in the corresponding $W'_i$ after shifting. Invoke §1 for $P_x,R_x$ and their intersections with $W'_1-x,W'_2-x$. It gives $P'_x\subseteq P_x$, $R'_x\subseteq R_x$ with the required shifted containments, joint bad fraction at most $\theta_{i+1}$ and costs at most $c_{i+1}$ relative to $T,M$.

Keep these $x$ as the new shift set. This has retained at least half of $X'$. The shift values themselves are unchanged. If $i<\ell$ continue with the next level. Otherwise take the terminal step.

## 5. Terminal comparison and restart

At the end of §4 let $c=c_{\ell+1}$ and $K=K_\ell$. We have $c=O(r)$ and $c=o(\min(J,K))$ uniformly, since $K\ge20J/\sqrt{B_0}$ and $r\le L$. Our sources at the surviving shifts lie in $T,M$, their bad fraction is at most $10^{-8}$, and their shifts lie in two sets of sizes at most $e^K|T|,e^K|M|$. These are the hypotheses of [AF §5](AFproof.md). When $B_0<1$, take the initial sources themselves, $X=Q$, $c=0$, $K=J$, with both shifted containers equal to $D^+$.

In either case the two lengths $\lceil C_3J\rceil,\lceil C_3K\rceil$ give a subset $Z$ of the current $X$ with
\[
                   \log(|X|/|Z|)=O(Jc+K^2).
\]
To recall the key point, require the long unshifted and short shifted lists to have common images on $Z$. For a new anchor $a\in Z$, compare the hit rate from $P_a$ at $q+a-x$ with that from $P_x$ there, then with the rate from $P_a$ at $q$. Here $q\in R_a$. The first comparison uses the domain $D^+$ and the second uses only the smaller shifted domain containing $q+a$. The exceptional set bounds of AF §5 apply with $e^{-c}|M|$ as lower bound on $|R_a|$. It follows with $Y=P_a$, $H=R_a$ that
\[
       \mathbb E_{y\in Y,z\in H} F(y-z+x-a)\ge0.994\sigma\qquad(x\in Z).          \tag{11}
\]
If either $\mathcal E(Y,Y)$ or $\mathcal E(H,H)$ is at least $2\sigma$, use that set as $P_{s+1}$ and restart. Otherwise AF §6 applies to (11). It gives an increment by a factor $\lambda$ with $\log\lambda\gg s$, at a rank cost $O(1+\log(|Q|/|Z|))$. The log inverse radius increases by $O(\log(dL))$ once the polynomial bound below is established. This argument uses a single shift average with fixed anchor and a fixed small cutoff in the local spectrum lemma.

## 6. Budgets

In a stage with $B_0\ge1$, each growth step increases the sum of the two log sizes by at least $K_i/2$. In fact $Lj/K_i\ll Lr/J$, and the implicit constant in (10) is independent of $C_1$. Choose $C_1$ sufficiently large. The total available increase is at most $2J$, so every initial segment satisfies
\[
                       \sum_{\rm moves}\sqrt{B_i/B_0}\le1/5.                  \tag{12}
\]
It follows that the threshold is always at least $0.995\sigma$, that there are at most $\sqrt{B_0}$ moves, and that the sum of $j$ over all moves is $O(r)$. Each side therefore loses at most $O(Lr)$ in log size during the entire stage. This includes the terminal choice of either source, and initialization since $r\ge1/\delta$. In a stage with $B_0<1$ the cost is only $O(L)$. We can use the initial size bounds and all subsequent ones inductively because
\[
             \sum_{s\le 3L} L(1+L\delta/s)=O(L^2).
\]
Only the estimates for individual losses enter this last bound. They remain valid if growth is always on one side and the restart picks the other. There is no dependence of these losses on $C_1$.

The geometric check is identical to AF §7. There are at most $3L^{3/2}$ growth steps before the next increment. A new point adds at most one member of $Q-Q$ to an old point. All shifts used in the weak tests are in $Q$, and the last comparison uses at most another member of $Q-Q$. The extra fractional radius, even allowing the next move before using (12), is at most $(6L^{3/2}+10)\rho<h_0$. Thus every required point stays in $D^+$, independently of the size induction.

For the terminal round of the successful stage, at level $i$ the shift cost by (6), (8) and §4 is bounded by
\[
     O\left(\frac{(C_i+c_i)^2}{B_i}
            +\frac{(C_i+c_i)B_i}{\delta^4}
            +\log(4/\delta)\right).                                           \tag{13}
\]
We have $C_i\ll J$, $c_i\ll C_i$ and $C_i^2/B_i\ll J^2/B_0$ at every level, including the first. Summing (13), using $\sum_i B_i\le2B_0$, costs
\[
         O\left(\frac{J^2\log L}{B_0}+\frac{JB_0}{\delta^4}
                       +(\log L)^2\right)
               = O\left(L^3s(\log L)^3\right).                                \tag{14}
\]
The final comparison costs $O(Jr+J^2/B_0)$, also covered by (14). For $B_0<1$ the direct cost $O(J^2)$ is covered as well since $s>L\delta^2$. This proves the bound on $\log(|Q|/|Z|)$. No costs for shifts carry over from a growth step or a restart.

The rank increase is consequently $O(L^3(\log L)^3\log\lambda)$ at each increment. The early increments of AC §3 have constant factor improvement and also satisfy this bound. Since the sum of $\log\lambda$ is at most $L$, the rank stays $O(L^4(\log L)^3)$ and the log inverse radius is $O(L\log L)$. Before the density exceeds one there must be a step producing many triples. Apply the volume bound AC (3) to the two regular windows at that step and use that restrictions and translations never increase the original number of triples. This gives (1).

Embed $[n]$ in the cyclic group of order $2n+1$. If the set is progression-free, all triples are diagonal, hence there are at most $n$. By (1), $\log n\ll L^5(\log L)^4$ with $L$ comparable to $\log(2n/|E|)$. If $L\le\log n$, bound $\log L$ from above by $\log\log n$ and solve. Larger $L$ already suffices. This proves (2). $\square$


## 7. Finite checks

[AGcheck.py](AGcheck.py) uses exact arithmetic to test the choice of rows and columns, both coordinate descriptions of the joint event, and the nonuniform mixture with an independent anchor test. Run `python -I AGcheck.py`. The [test log](AGcheck.log) includes 576 binary matrices, 50,268 eligible row sets, 322,728 list draws and 29,568 transfers between distinct shifts in groups of orders 5, 7, 9 and 11. The all-good and all-bad cases and lengths one through three are controls. Reversing the sign of the shift fails 21,977 times. Of 854 nonzero spread tests, 797 use unequal source sizes. The examples use enlarged error thresholds to exercise the events. They are checks on the mechanisms of the proof, with the asymptotic estimates justified separately above.

