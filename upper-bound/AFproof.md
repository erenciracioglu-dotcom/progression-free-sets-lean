# Sampling two sides together in the three-term problem

**Status.** Proved below as a paper argument. No priority claim or external review. The group and interval bounds here have a [Lean certificate](AFDocs.md), independently replayed by Lean4Lean. There is a [separate verification](AEDocs.md) of the earlier power $2/11$. All logarithms are natural.

**Theorem.** For an absolute $C$, if $E$ has density $\alpha>0$ in a finite abelian group of odd order $N$, there are at least
\[
                 N^2\exp(-C L^{16/3}\log(2L)),\qquad L=\max(2,\log(2/\alpha))
                 \tag{1}
\]
ordered triples in $E$ with $x+y=2z$, including the diagonal. In particular
\[
                   r_3(n)\ll n\exp\left(-c(\log n/\log\log n)^{3/16}\right).        \tag{2}
\]

We use the initial moment argument from [ACproof](ACproof.md), the weighted sifting lemma from [ADproof](ADproof.md) and the idea of several successive sampling accuracies from [AEproof](AEproof.md). Those notes build on Kelley–Meka, Bloom–Sisask and Raghavan. The changes here are to let either side grow, to preserve a high density of good pairs when restricting **both** sides, and to use a shorter sample for the shifted tuple than the unshifted one in the last step. This is possible because both shifted sets now lie in small sets. It is important that all the shifts used for growth are small compared with a single initial Bohr set. That lets us bound exceptional points only where needed.

## 1. A rectangle lemma

Let $P,Q$ be nonempty finite sets and let some pairs in $P\times Q$ be bad. Fix $P'\subseteq P,Q'\subseteq Q$. Choose two independent lists of $m$ independent uniform elements each, one list from $P$ and one from $Q$. Let $B\ge1$, $0<\theta<1$, $m\ge B/\theta^2$. Suppose with probability at least $\exp(-2mB)$ the following hold together.

1. At least $4m/5$ of each list are in the respective primed set.
2. Among the $m^2$ pairs of list positions at most $4\theta m^2$ give bad pairs.

Then there are $U\subseteq P',V\subseteq Q'$ with $|U|\ge e^{-C_0B}|P|$, $|V|\ge e^{-C_0B}|Q|$, and bad fraction at most $10^5\theta$. One can take $C_0=3000$.

**Proof.** Condition on the event and denote the two random lists by $Y,Z$. For probability measures write $D(p\Vert q)=\sum p_i\log(p_i/q_i)$, with the standard conventions for zeros. This is nonnegative by concavity of log. We use the chain rule for relative entropy, obtained by expanding each joint log likelihood as the sum of its marginal and conditional log likelihoods. Mutual information $I(A;B\mid C)$ denotes the average, over $C$, of the relative entropy of the conditional joint law with respect to the product of its conditional marginals.

The relative entropy of the conditioned law with respect to the original uniform law is at most $2mB$. It is the sum of the two marginal relative entropies and $I(Y;Z)$. Pick independent uniform indices $i,j$ and expose the two prefixes $Y_{<i},Z_{<j}$. Write $p,q$ for the conditional laws of $Y_i,Z_j$ and $r$ for their conditional joint law. The chain rule gives
\[
 \mathbb E D(r\Vert p\times q)=\frac1{m^2}
   \sum_{i,j} I(Y_i;Z_j\mid Y_{<i},Z_{<j})=\frac{I(Y;Z)}{m^2}\le 2B/m .
\]
Indeed first sum in $j$ and then in $i$. Also $\mathbb E D(p\Vert u_P)\le2B$ and $\mathbb E D(q\Vert u_Q)\le2B$, with $u$ uniform. For the first inequality expose **all** of $Z$ instead of $Z_{<j}$. This only increases the expected relative entropy by convexity, and the sum over $i$ is at most $2mB$ by the chain rule. The other inequality interchanges the lists.

For any event $H$, $|r(H)-(p\times q)(H)|\le\sqrt{D(r\Vert p\times q)/2}$. To see this, partition into $H,H^c$ and use nonnegativity of the conditional entropies. The binary relative entropy as a function of its first parameter has minimum zero at the second parameter and second derivative at least 4. Endpoints follow by limits or immediately. The expected bad mass under $p\times q$ is therefore at most $4\theta+\sqrt{B/m}\le5\theta$ by Cauchy–Schwarz. Also $\mathbb E(1-p(P')),\mathbb E(1-q(Q'))\le1/5$.

There is a choice of indices and prefixes for which $p(P'),q(Q')\ge1/4$, both marginal relative entropies are at most $100B$, and the product bad mass is at most $100\theta$. By Markov the sum of the five failure probabilities is at most $2(4/15)+2/50+1/20<1$. Delete the atoms with $p(y)>e^{2000B}/|P|$ and similarly for $q$. On each side the deleted mass is at most $(100B+1)/(2000B)<1/8$, since the negative part in the relative entropy has magnitude at most 1 by $t\log t\ge-1/e$. Keep just the remaining primed points and renormalize. This increases bad mass by at most 64. Each atom now has mass at most $8e^{2000B}$ divided by its original set size.

For a probability vector with maximum atom $1/h$ or smaller, the uniform mean of the $\max(1,\lfloor h\rfloor)$ smallest losses on its support is at most the weighted mean, by ordering. Take these rows with smallest bad mass against the current columns, then these columns with smallest bad mass against the selected uniform rows. This keeps at least the asserted sizes and proves the lemma. $\square$

See [AFrectangle.md](AFrectangle.md) for an independent proof using products of weights in place of entropy.

## 2. Setup for one increment

We may enlarge $L$ to a sufficiently large absolute constant. Work at any step of AC §3 with density $\alpha_*\ge\alpha$. In the absence of an early increment or sufficiently many triples, that section and the initial sifting of AC §4 give $A\subseteq B_1$ with relative density $\beta\ge0.9995\alpha_*$ and
\[
 F=b(\mu_A\circ\mu_A),\quad b=|B_1|/N,\qquad 0\le F\le1/\beta.
\]
Here normalized densities and convolution are as in AC. Write $\mathcal E(U,V)=\mathbb E_{y\in U,z\in V}F(y-z)$. There is a centered regular Bohr set $D$ of rank $d$ equal to the old rank (at least 1), radius at least the old radius times $(c/d)^{O(1)}$, and a nonempty $P\subseteq D$ with $\log(|D|/|P|)=O(L^2)$ and $\mathcal E(P,P)\ge1.03$. See AD (4).

Let $h=c_0/d$ as in AC, $D^+=D_{1+h}$, so $|D^+|\le2|D|$. Choose a centered regular $Q=D_\rho$ with
\[
                   h/(2000L^2)\le\rho\le h/(1000L^2).
\]
Every set appearing as a source or test below stays in $D^+$, including all translates required for the tests. We verify this in §7. In particular $S=\{w:F(w)\ge u\}$ can be used on the whole group, with no restriction on $|S|$.

Stage $s=1,2,\ldots$ begins with $P_s$ of self-correlation $\sigma=\mathcal E(P_s,P_s)\ge1.03\cdot 2^{s-1}$, starting with $P_1=P$. Thus $s\le3L$. The inverse log size budget is $J=C_1L^2$, for a sufficiently large absolute $C_1$. All sets $T,M$ at the start of a round have $|D^+|/|T|, |D^+|/|M|\le e^J$.

For $s<L^{2/3}$ set
\[
 R=\sqrt L/s^{2/3},\qquad B_* = L^{1/3}/\sqrt s,\qquad b_0=B_*,\qquad
 b_{i+1}=b_i^{2/3}\quad(b_i>4).
\]
Stop at the first $b_\ell\le4$. Thus $1\le B_*$, $1\le R$, $\ell=O(\log\log L)$. Use
\[
 B_i=B_*b_i,\qquad K_i= 20J\sqrt{B_i}/R,\qquad
 \theta_i=10^{-8}(10^5)^{i-\ell-1}.                                              \tag{3}
\]
The choices satisfy $\theta_0^{-1}\le(\log L)^{O(1)}$ and $1+\log(1/\theta_0)=O(B_*)$, since the length depends only on $B_*$. For $s\ge L^{2/3}$ use $\theta_0=10^{-8}$ and the direct method of §6.

Initialize the stage by applying AD §2 weighted sifting to $P_s,P_s$ with the lower bound $\mathbb E F^j\ge\sigma^j$, a small fixed fractional threshold loss (say $10^{-4}$) and $j=O(1+\log(1/\theta_0))$. Here and below, from a pair with bad probability at most $\theta_0^2/100$, delete rows and columns with initial bad probability greater than $\theta_0/2$. Each side loses at most $\theta_0/50$ of its points or mass. The remaining rows and columns separately have bad probability at most $\theta_0$. With uniform inputs and restrictions this gives nonempty $T,M\subseteq P_s$ with
\[
 \Pr_{z\in M}(y-z\notin S)\le\theta_0\ (y\in T),\qquad
 \Pr_{y\in T}(y-z\notin S)\le\theta_0\ (z\in M).                                  \tag{4}
\]
Here $S=\{w:F(w)\ge u\}$ and the initial $u=(1-10^{-4})\sigma$. Each log size decreases by $O(L(1+\log(1/\theta_0)))$. The same $(T,M,u)$ notation is used for later rounds of this stage, retaining (4) and $u\ge0.995\sigma$.


## 3. One level of simultaneous sampling

Throughout a round $S,T,M,u$ are fixed. Level $i$ has a set $X$ of possible shifts in a translate of $Q$, and for each $x\in X$ two sources $T_x\subseteq T, M_x\subseteq M$. On $T_x\times M_x$ the fraction of pairs with $y-z\notin S$ is at most $\theta_i$. The sizes satisfy
\[
     |T_x|\ge e^{-c_i}|T|,\quad |M_x|\ge e^{-c_i}|M|,\qquad
                  c_i=C_0\sum_{j<i}B_j=O(B_0).
\]
There are two fixed sets $W_1,W_2$ containing $T_x+x$ and $M_x+x$ for each $x$. Initially $X=Q$, the sources are $T,M$, and $W_1=W_2=D^+$. At later levels $|W_1|\le e^{K_{i-1}}|T|$ and $|W_2|\le e^{K_{i-1}}|M|$.

Write $B=B_i,K=K_i$, and choose $m=\lceil 20 J/B\rceil$. We have $m\ge B/\theta_i^2$ for sufficiently large $L$, since $B\le L^{2/3}$ and $1/\theta_i$ is polylogarithmic in $L$. For each $x$ take two independent uniform lists $\mathbf y,\mathbf z$ of length $m$, from $T_x,M_x$. For a pair of test points $p,q$ define the event
\[
 \begin{split}
 &\#\{(j,k): y_j-z_k\notin S\}\le4\theta_i m^2,\\
 &\#\{j:y_j-q\in S\}\ge0.9m,\qquad
   \#\{k:p-z_k\in S\}\ge0.9m .                                                   \tag{5}
 \end{split}
\]
Call a test pair rare for $x$ if the probability of (5) is less than $e^{-mB}$. The expected number of rare pairs in $D^+\times D^+$ on which (5) holds is at most
$|D^+|^2 e^{-mB}<|T||M|/100$. By Markov, with probability at least $1/2$, the first line holds and at most $|T||M|/8$ such rare pairs pass (5).

Count the images $(\mathbf y+x,\mathbf z+x)$ of these successful pairs of lists. A single pair of images occurs for every $x$ in a set $X'\subseteq X$ with
\[
      |X'|\ge\frac{|X|}{2}
        \left(\frac{e^{-2c_i}|T||M|}{|W_1||W_2|}\right)^m.                        \tag{6}
\]
Fix $a\in X'$ as anchor and write $U=T_a,V=M_a$, $Z=a-X'$. Then $Z$ lies in a translate of $Q$ and in $Q-Q$. For each $\delta=a-x\in Z$, the two anchor lists shifted by $\delta$ are lists for $x$, so their entries all belong to $T,M$ respectively. By (4) at most $20\theta_0$ of the pairs $(p,q)\in T\times M$ fail the second line of (5) for these shifted lists. This line is the same for the anchor lists tested at $(p-\delta,q-\delta)$. These latter testing pairs lie in $(D^+)^2$. The first line holds for the anchor, and at most $1/8$ of the testing pairs are rare and pass. We conclude that for each $\delta\in Z$, on at least $3/4$ of $T\times M$,
\[
       \Pr_{U^m,V^m}\big((5)\text{ at }(p-\delta,q-\delta)\big)\ge e^{-mB}.          \tag{7}
\]
The probability here uses fresh lists from the **fixed** anchor sources. There is no requirement that $T_x,M_x$ have uniformly good rows and columns against one another. We used (4) only against the full sets.

## 4. Spread or compression

Take independent uniform $y\in U,z\in V,\delta\in Z,p\in T,q\in M$. Let $w_1,w_2$ be the distributions of $y+\delta,z+\delta$ and let
\[
    W'_1=\{t:w_1(t)\ge e^{-K}/|U|\},\qquad
    W'_2=\{t:w_2(t)\ge e^{-K}/|V|\}.
\]
They have sizes at most $e^K|U|,e^K|V|$. Test the two probabilities
\[
 \Pr[y+\delta\notin W'_1,\ y+\delta-q\in S],\qquad
 \Pr[z+\delta\notin W'_2,\ p-(z+\delta)\in S].                                   \tag{8}
\]

### If either probability is at least $e^{-100B}$

Suppose it is the first. Use $w_1$ conditioned outside $W'_1$ and the uniform measure on $M$. The success probability is at least $e^{-100B}$ and the first measure has atoms at most $e^{100B-K}/|U|$. Take
\[
                  v=10^{-3}\sqrt B/R,\qquad j=\lceil C_2 R\sqrt B\rceil .
\]
Here $B\le B_0=L^{2/3}/s\le R^2$ for $s<L^{2/3}$, so $v\le10^{-3}$. For a large enough absolute $C_2$ we have $jv\ge100B$ and $2e^{-jv}\le\theta_0^2/100$. The $j$-th moment norm of $F$ on the pair is at least $e^{-100B/j}u\ge (1-v)u$. This exceeds 1. Apply weighted sifting at $(1-v)u$ with loss $v$, giving a new threshold $(1-v)^2u$ and bad probability at most $\theta_0^2/100$. Each mass retained is at least $\exp(-O(LR\sqrt B))$.

The restricted second measure is uniform. Replace the restricted first measure by the uniform measure on $\max(1,\lfloor1/p_{\max}\rfloor)$ support points having the smallest individual bad probabilities against that second measure. Here $p_{\max}$ is its largest atom after restriction and normalization. The average failure does not increase by the ordering argument of §1. Prune bad rows and columns as in §2. With subscripts denoting the new sets we obtain (4) and
\[
 \log |T_{\rm new}|\ge\log |T|+K-O(LR\sqrt B),\qquad
 \log |M_{\rm new}|\ge\log |M|-O(LR\sqrt B).                                     \tag{9}
\]
This absorbs $c_i=O(B_0)=O(L^{2/3})$ and $100B$. The same conclusion, interchanging the two size estimates, holds if it is the second probability in (8) that is large. End this round and start the next one on these sets.

### If both probabilities are smaller

For at least half the shifts $\delta$ in $Z$ each conditional probability in (8) is at most $e^{-80B}$. Fix any such shift. For at least $3/4$ of pairs $p,q$ both conditional probabilities, now averaging just $y$ or just $z$, are at most $e^{-50B}$. Choose one such test pair satisfying (7). In the random experiment in (7), the chance that at least $m/10$ first entries both hit and lie outside the first compressed set after shifting is at most $2^m e^{-5mB}$. The same holds for the second list. By (7), with probability at least
\[
                      e^{-mB}-2\cdot2^m e^{-5mB}\ge e^{-2mB}
\]
the first line of (5) holds and at least $4m/5$ of each list land in their respective compressed sets after shifting.

Apply §1 with $P=U,Q=V$, primed sets $U\cap(W'_1-\delta),V\cap(W'_2-\delta)$, bad edges $y-z\notin S$, and $\theta=\theta_i$. We obtain two sources $T'_\delta,M'_\delta$ of sizes at least $e^{-C_0B}|U|,e^{-C_0B}|V|$ with joint bad fraction at most $\theta_{i+1}$. These are inside $T,M$ and their shifts are inside $W'_1,W'_2$. Take the set of the retained $\delta$ as the next $X$ and all these new sources as its input. If $i<\ell$, continue at level $i+1$. Otherwise go to §5. In both cases at least $|X'|/2$ shifts remain.


## 5. Two different lengths at the last step

Use the final compressed sources from §4, now denoted by $T_x,M_x$ with $x\in X$, and set $c=c_{\ell+1}=O(B_0)$ and $K=K_\ell$. Write $W_1,W_2$ for their shifted containers, so $|W_1|\le e^K |T|$ and $|W_2|\le e^K |M|$. We have $|T_x|/|T|,|M_x|/|M|\ge e^{-c}$ and bad fraction at most $10^{-8}$ on $T_x\times M_x$. Here $X\subset Q-Q$ still lies in a translate of $Q$.

Put $F_x(q)=\Pr_{y\in T_x}(y-q\in S)$. For each $x$ take two independent lists from $T_x$, of lengths
\[
                      m_1=\lceil C_3 J\rceil,\qquad m_2=\lceil C_3 K\rceil.
\]
From the first list form the empirical version of $F_x(q)$, and from the second, shifted by $x$, form the empirical version of $F_x(q-x)$. Fix $\eta=10^{-6}$. With probability at least $1/2$ both of the following hold.

* The first empirical function differs from $F_x$ by at most $\eta$ except at at most $\eta e^{-c}|M|$ points of $D^+$.
* The second empirical function differs from $F_x(\cdot-x)$ by at most $\eta$ except at at most $\eta e^{-c}|M|$ points of $W_2$.

Indeed the pointwise tail bound for a length $m$ list is $2\exp(-m\eta^2)$ by exponential Markov, as in [AEStrong.lean](AEStrong.lean). Sum on the respective domains and apply Markov. The two domains have sizes at most $e^J|M|,e^K|M|$, and $c=o(\min(J,K))$ uniformly. Choose $C_3$ sufficiently large.

Count the images of the first list unshifted and the second shifted. A common pair of images occurs for a subset $X'\subseteq X$ with
\[
             \log(|X|/|X'|)\le \log 2 + m_1 c + m_2(K+c)
                              =O(JB_0+K^2).                                     \tag{10}
\]
The first list takes values in $T$, rather than an enlarged container. Fix $a\in X'$ and use $Y=T_a$, $H=M_a$ as fixed sets. For every $x\in X'$ and $z\in H$ compare
\[
           F_a(z+a-x),\quad F_x(z+a-x),\quad F_a(z).
\]
The first two values are compared using the common unshifted empirical function at $z+a-x\in D^+$. The last two are compared using the common shifted empirical function at $z+a\in W_2$. The maps of $z$ in both comparisons are injective. Thus after averaging over $H$ the total difference in the two comparisons is at most $8\eta$, including all exceptional points, since $|H|\ge e^{-c}|M|$. The last value has average at least $1-10^{-8}$. It follows that
\[
       G(x-a):=\mathbb E_{y\in Y,z\in H} F(y-z+x-a)\ \ge\ 0.994\sigma
                       \qquad(x\in X').                                         \tag{11}
\]
In particular the test point $z+a$ always belongs to the small container $W_2$. We need (11) for one shift and a fixed anchor only.

## 6. Completion of a stage

For the large stages $s\ge L^{2/3}$, take $X=Q$ and $T_x=T,M_x=M$ in §5 immediately after initialization. Use $W_1=W_2=D^+$, $K=J,c=0$. The same proof gives (11) at cost $O(J^2)$.

In either case if $\mathcal E(Y,Y)$ or $\mathcal E(H,H)$ is at least $2\sigma$, take the respective set as $P_{s+1}$ and restart. Otherwise by AD (3), Plancherel and Cauchy–Schwarz,
\[
                         \sum_\chi |\widehat G(\chi)|\le2\sigma .
\]
Translate $X'$ into $Q$ for purposes of local Chang, preserving all absolute Fourier coefficients. Use the local spectrum lemma AC §2.1 with the half-spectrum replaced by the threshold $\kappa=10^{-4}$. This only changes absolute constants. Indeed take the size limit $m=C\kappa^{-2}\log(2|Q|/|X'|)$ rounded up and the Riesz factors $1+(\kappa/2)u_\lambda$ in that proof. The lower bound from logarithms is $\exp(\kappa^2 m/4)$, and the upper estimate there is unchanged with $(1+\kappa/2)^m$ in place of $(5/4)^m$.

With $\tau=10^{-4}$ obtain a regular Bohr set $V$ of rank $d+O(\log(2|Q|/|X'|))$ and radius at least the radius of $Q$ times $c'/(d^2\log(2|Q|/|X'|))$. Fourier inversion gives
\[
 \left|\mathbb E_{v\in V,x\in X'} G(x-a+v)-\mathbb E_{x\in X'} G(x-a)\right|
        \le (\tau+2\kappa)2\sigma .
\]
On the spectrum use $|1-\chi(v)|\le\tau$. Off it use $|\widehat{\mu_{X'}}(\chi)|\le\kappa$. Consequently for some translate of $V$ the relative density of $A$ is at least $0.993\sigma\beta$. This follows directly on writing $F(w)=b\mathbb E_{t\in A}\mu_A(t+w)$ and averaging. The input density thus increases by a factor $\lambda\ge0.992\sigma$ after translating and restricting, with $\log\lambda\gg s$.

## 7. Size and rank accounting

We verify all the inductive budgets. In a small stage every spread move grows $\log|T|+\log|M|$ by at least $K_i/2=10J\sqrt{B_i}/R$, by (9) on choosing $C_1$ large. Indeed $R^2\le L$ and all implicit constants in the losses in (9) are independent of $C_1$. The available increase at the beginning is at most $2J$. Thus
\[
                      \sum_{\rm moves}\sqrt{B_i}\le R/5.                        \tag{12}
\]
This is valid for each initial segment. In particular at most $R$ moves occur in the stage, the sum of all $v$ is at most $1/5000$, and the threshold stays above $0.995\sigma$. Each side loses at most $O(LR^2)$ in log size from all these moves. The initial loss and the final restrictions in §5 are covered by this same estimate, since $1+\log(1/\theta_0)\ll B_*\le R^2$ and $c=O(B_0)\ll L$. A large stage costs $O(L)$ with no moves. Since
\[
                    \sum_{s<L^{2/3}} LR_s^2
                   =L^2\sum_{s<L^{2/3}}s^{-4/3}=O(L^2),
\]
we maintain the inverse log size budgets up to the last stage, increasing $C_1$ once at the outset. This argument uses the individual lower bounds for the two log sizes even when a restart picks the smaller set.

Here are the geometric details for this induction. All new points are obtained from old ones by at most one member of $Q-Q$ per move. Without a move all new sources are subsets of old sets. Across at most $3L$ stages with at most $\sqrt L$ moves per small stage there are at most $3L^{3/2}$ moves. When checking one additional move or an auxiliary shift or test, allowing ten extra members of $Q$ suffices. The fractional radius used beyond $D$ is at most $(6L^{3/2}+10)\rho<h$. This proves the required inclusions in $D^+$, also before proving (12) at the next move. In particular it covers $z+a-x$ in §5 and the shifted test pairs of §3. There is no cost for narrowing the ambient scales at each restart.

It remains to estimate $|X'|$ relative to $Q$ in the successful round. No charge for the size of any shift set is carried forward from a previous round or stage. In a small stage the first application of (6) costs $O(J^2/B_0)=O(L^{10/3}s)$. Each subsequent application at $i+1$ costs, including the discarded half,
\[
 O\left(\frac{JK_i}{B_{i+1}}\right)
   = O\left(L^{10/3}s^{11/12} b_i^{-1/6}\right).
\]
Here $c_i=O(B_0)\ll K_i$. The inverse sixth powers sum to $O(1)$ because the $b_i$ decrease by at least a fixed ratio until stopping. The cost (10) is
\[
               O(JB_0+K_\ell^2)
              =O(L^{8/3}/s+L^{10/3}s^{5/6})=O(L^{10/3}s).
\]
For a large stage $J^2=O(L^{10/3}s)$ directly. Hence each increment adds $O(L^{10/3}\log\lambda)$ to the rank and loses $O(\log(dL))$ in log radius. The early increments of AC §3 satisfy the same bounds, with constant $\lambda>1$. Since $\sum\log\lambda\le L$, the rank stays $O(L^{13/3})$ and the inverse radius has log $O(L\log(2L))$. There must be a triple-producing step before the density exceeds one. The usual volume estimate (AC (3)) on its two windows and the good case in AC §3 give (1). Restrictions and translations never increase the original count.

Finally embed $[n]$ into the cyclic group of order $2n+1$. For a progression-free set the only solutions are diagonal. Comparing with (1) gives $\log n\ll L^{16/3}\log(2L)$, with $L$ comparable to $\log(2n/|E|)$. If $L\le\log n$ use $\log(2L)\ll\log\log n$ and solve, and if $L>\log n$ the desired bound already follows. This proves (2). $\square$


## 8. Independent tests

The companion [AFcheck.py](AFcheck.py) checks individual steps by enumeration. Run `python -I AFcheck.py`. This does not verify the entire argument.

* In 6,528 finite matrix experiments with two or three choices per entry and list lengths 2 to 4, 6,211 conditioning events were nonempty. The 27,573 index pairs checked both chain-rule identities and the marginal bounds by integer products, exponentiating rational logarithmic identities after clearing denominators. The numerical check of the total variation estimate uses floating point. The all-good and all-bad matrices are controls.
* In groups of orders 5, 7, 9 and 11, 208 pairs of varying sources gave 1,251 shared image fibers and 64,084 tests of the weak anchor implication. The wrong sign failed 434 times. In the final comparison with list lengths three and two, 171,611 tests gave 13,434 sharp nonzero inequalities. There were 537 instances where the error on the small domain was strictly less than on the entire group. Using the incorrect sign failed 4,888 times.
* An additional 20,000 integer weight vectors tested the ordering step used when passing to uniform sets.

