# Repeating the sampling step at different accuracies

**Status. Proved, with a Lean certificate for both conclusions (1) and (2).** See [AEDocs.md](AEDocs.md) for the exact statements and numerical choices, which differ slightly from this exposition. The comparison with Rankin is a paper corollary. This strengthens [ADproof.md](ADproof.md), with the same background of [ACproof.md](ACproof.md). No external review or priority claim.

**Theorem.** In an abelian group of odd order $N$, every set of density $\alpha>0$ contains at least
\[
               N^2\exp(-C L^{11/2}\log(2L)),\qquad L=\max(2,\log(2/\alpha)),        \tag{1}
\]
ordered solutions of $x+y=2z$, counting also $x=y=z$. The constant $C$ is absolute. In particular, for an absolute $c>0$ and $n$ sufficiently large,
\[
            r_3(n)\le n\exp\left(-c(\log n/\log\log n)^{2/11}\right).              \tag{2}
\]
This implies $r_3(n)=o(r_k(n))$ for fixed $k\ge33$ as in AD. The asymptotic formula and the consecutive ratios are still unresolved.

The main additional observation is that when the shifted points concentrate, the source can be restricted to those landing in the small set. Every source point still has its original guarantee against the other set. One common shifted sample, with a new size, then gives a stronger conclusion about a smaller family of shifts. When the shifted points spread out instead, we choose how much to lower the threshold in proportion to the gain in cardinality.

## 1. Setup

Retain AD §§2–3 including its weighted sifting lemma and initialization, except that the parameters in AD (5) are replaced by
\[
         R=\left\lceil \frac{\sqrt L}{s}\right\rceil,\qquad J=C_2 L^2.              \tag{3}
\]
Two parameters $B,K$ will now vary within a round. Stage $s$ starts from $P_s\subseteq D_i$ with self-correlation $\sigma\ge1.03\cdot2^{s-1}$, where $F=b(\mu_A\circ\mu_A)$ is the autocorrelation in AD §2, $\beta\gg\alpha$, $0\le F\le1/\beta$. As before $s\le C_1 L$. Write $D=D_i,D'=D_{i+1}$.

In a round we have sets $M\subseteq D$ and $Y$ inside a fixed translate of $D'$ with logarithms of inverse relative densities at most $J$. Every $y\in Y$ satisfies
\[
                    \Pr_{z\in M}(F(y-z)\ge u)\ge1-\epsilon,\quad\epsilon=10^{-4}. \tag{4}
\]
The threshold begins at $(1-3\epsilon)\sigma$ in the stage and will remain at least $0.995\sigma$. The same $Q$ as in AD §3 has radius between $h/(8R)$ and $h/(4R)$ times that of $D'$. At most $R$ moves $Y\gets Y_{\rm new}\subseteq Y+Q-Q$ fit the reserved space. We still have $|Y+Q|\le2|D'|$. Replacing $Y$ by subsets between these moves takes no extra space.

## 2. A general sampling observation

Throughout a round fix
\[
 S=\{w:F(w)\ge u\}\cap(Y-M)
\]
using the initial $Y$ of the round. For a subset $T\subseteq Y$ put $F_T(z)=\Pr_{y\in T}(y-z\in S)$. Thus (4) holds with $1_S(y-z)$ for the event. We have $|S|,|Y-S|\le2|D|$.

Suppose $X_0$ is a nonempty set of shifts contained in a translate of $Q$. For each $x\in X_0$ let $T_x$ be a nonempty subset of $Y$ and suppose a finite set $W$ contains $T_x+x$ for all $x$. For any parameter $a\ge1$ used below let
\[
                  B=10a,\qquad m=\lceil20J/B\rceil .
\]
For each $x$ separately, at least half the tuples $\mathbf y\in T_x^m$ have at most $|M|/100$ points $z$ at which
\[
       m^{-1}\sum_j 1_S(y_j-z)\ge1/2\quad\text{and}\quad F_{T_x}(z)<e^{-B}.
\]
Indeed $F_{T_x}$ vanishes off $Y-S$, so the same union bound as in AD §4 gives expected exceptional count at most $2|D|e^{-8J}$.

Counting the shifted tuples in $W^m$, some single $\mathbf w$ is obtained from such tuples for all $x$ in a subset $Z$ of $X_0$ with
\[
               |Z|\ge\frac{|X_0|}2
                       \left(\frac{\min_{x\in X_0}|T_x|}{|W|}\right)^m .          \tag{5}
\]
Choose $x_*\in Z$, put $T=T_{x_*}$ and $X=x_*-Z$. Then $X\subseteq Q-Q$ and $X$ still lies in a translate of $Q$, since $Q$ is symmetric. For each $\delta=x_*-x$ with $x\in Z$,
\[
                  \Pr_{y\in T,z\in M}(y+\delta-z\in S)\ge0.9 e^{-B}.             \tag{6}
\]
In fact the empirical average with tuple $\mathbf w-x$ has mean at least $1-\epsilon$ over $M$ by (4). It agrees at $z$ with the empirical average for $\mathbf w-x_*$ evaluated at $z-\delta$. Use the good tuple property for $x_*$, as in AD §4. This proof works for varying $T_x$. Only the set for the anchor $x_*$ is retained.

## 3. Different accuracies in one round

Begin with $a_0=R$ and as long as $a_i>4$ put $a_{i+1}=a_i^{2/3}$. Stop the list at $a_m\le4$ (here $m$ just indexes the last level). At a level with $a=a_i$ set
\[
             B=10a,\qquad K=4J\,\frac{\sqrt a}{R}.                               \tag{7}
\]
Two elementary bounds are
\[
                  \sum_i a_i=O(R),\qquad \sum_i a_i^{-1/6}=O(1).                 \tag{8}
\]
Indeed at each nonterminal level the next term is smaller by a factor at least $4^{1/3}$. The reciprocals to power $1/6$ have a geometric bound when read backwards.

For the first level apply §2 with $X_0=Q,T_x=Y,W=Y+Q$ and $a=R$. We get $T=Y$, a set $X$ satisfying (6), and $\log(|Q|/|X|)\ll J^2/R$. In general we enter a level with a subset $T\subseteq Y$ and such a set $X$, with (6) at that level's $B$. The letter $Y$ continues to denote the initial set of this round.

Put $w(v)=\Pr_{y\in T,x\in X}(y+x=v)$ and
\[
                      W=\{v:w(v)\ge e^{-K}/|T|\}.
\]
If $w(W)<e^{-B}/4$ we make the move in §4 below and end the round. Otherwise $|W|\le e^K|T|$ and for a subset $X_0\subseteq X$ of size at least $e^{-B}|X|/8$ we have
\[
                  T_x=\{y\in T:y+x\in W\},\qquad |T_x|\ge e^{-B}|T|/8.            \tag{9}
\]
For a nonterminal level apply §2 with these $X_0,T_x,W$ and the next parameter $a^{2/3}$. This gives the $T,X$ for that next level. The added logarithmic cost for the shift set in (5) is at most
\[
     B+\log16+\left\lceil 2J/a^{2/3}\right\rceil(K+B+\log8)
                         \ll \frac{J^2}R\, a^{-1/6}.                              \tag{10}
\]
Here $a\le R\ll\sqrt L$, so $K\gg B+1$. The total of (10) is $O(J^2/R)$ by (8), irrespective of the number of levels. The loss in $\log|T|$ in the transition is at most $B+\log8$. At every level of the round we thus have
\[
             |T|\ge |Y|e^{-O(R)},\qquad |X|\ge |Q|\exp(-O(J^2/R)).                 \tag{11}
\]

### The final level in case of concentration

If $a\le4$ and (9) holds, use AD §5, taking $T$ as its source and $T_x$ as the varying subsets. We keep the same $S$ from §2, since every point of $T_x$ satisfies (4) with this $S$. The two-tuple count gives a subset $X_1\subseteq X_0$ of logarithmic cost relative to $Q$ at most
\[
          O\left(J^2/R+J(K+B+1)\right)=O(J^2/R)
\]
by (7), (11) and $a\le4$. Translate $X_1$ into $Q$ using its containing translate. All the differences in AD (12) remain unchanged. Take the fixed source $Y_*=T_{x_*}$ supplied by that argument. Its logarithmic loss relative to $Y$ is at most $O(R)$ by (9) and (11). As in AD §5 either one of $Y_*,M$ has self-correlation at least $2\sigma$, giving a restart, or a regular Bohr set of rank at most $d+O(J^2/R)$ and radius at least that of $Q$ times $(2dL)^{-O(1)}$ gives a density increment by a factor $\lambda\ge0.992\sigma$.

## 4. A move when the shifted points spread out

At the first level with $w(W)< e^{-B}/4$ use AD §4 with source $T$ and parameters
\[
                      v=10^{-3}\frac{\sqrt a}{R},\qquad j=\lceil C R\sqrt a\rceil .
\]
Indeed (6) gives probability at least $e^{-B}/2$ of $F(y+x-z)\ge u$ after conditioning $y+x$ to lie outside $W$. Taking $C$ large gives $jv\ge B+\log2$ and $2e^{-jv}\le\epsilon^2/2$. Weighted sifting and pruning give $Y_{\rm new}\subseteq T+X$, $M_{\rm new}\subseteq M$ satisfying (4) with $u_{\rm new}=(1-v)^2u$. Using (11), the two cardinality estimates become
\[
 \begin{split}
 \log |Y_{\rm new}|&\ge\log |Y|+K-C_4 L R\sqrt a,\\
 \log |M_{\rm new}|&\ge\log |M|-C_4 L R\sqrt a.                                   \tag{12}
 \end{split}
\]
The $O(R)$ losses of (11) are included in $C_4 L R\sqrt a$. Importantly, $X\subseteq Q-Q$ whatever the number of intermediate levels. Only this move adds positions to the source. Begin a fresh round at $a_0=R$ with the new sets.

## 5. Accounting

Choose $C_2$ large enough that $C_4 L R\sqrt a\le K/2$ for every possible move. This uses $R^2\le4L$ and $J=C_2L^2$. Each move grows the first side by at least $2J\sqrt a/R$ on the logarithmic scale. So within a stage,
\[
                           \sum_{\text{moves}}\sqrt a\le R/2,                    \tag{13}
\]
as long as its initial relative density was at least $e^{-J}$. To spell out the induction, before a next move we know (13) for all previous ones. Their number is at most $R/2$, so this move still fits inside $D'$ after translation, also for $R=1$. Its starting threshold has remained at least $(1-3\epsilon)(1-0.001)\sigma>0.995\sigma$. This is enough for sifting with $(1-v)u>1$. After the move, adding (12) proves (13) again by the available space. It follows that the number of moves is finite and that the total fractional threshold loss from them is at most $0.001$.

The constants in the costs in (12), (11) and AD's initialization are independent of $C_2$. Using (13), the cost in the two logarithms of inverse relative densities in a stage, including initialization and restart, is at most $O(L R^2)$. Over all stages,
\[
              L\sum_{s\le C_1L}\left\lceil \sqrt L/s\right\rceil^2=O(L^2).
\]
Together with (4) of AD this justifies every density bound by choosing $C_2$ sufficiently large at the outset. In particular the start of each stage, and the start of each round, are covered by induction. Restarts terminate because $\sigma$ doubles.

In the successful stage, $s=O(\log\lambda)$ and
\[
                       J^2/R=O(sL^{7/2})=O(L^{7/2}\log\lambda).                   \tag{14}
\]
None of the intermediate levels requires a new Bohr set. The radius cost thus still satisfies AD (17). Summing over increments, the rank throughout is $O(L^{9/2})$ and the radius is at least $\exp(-O(L\log(2L)))$. Apply the terminal triple count as in AD §6 to prove (1), then the cyclic embedding to prove (2).


## 6. Finite checks

Run `python -I AEcheck.py` for independent exact tests. AEcheck.log records 465 instances on cyclic groups of orders 5, 7, 9 and 11. There were 27,411 anchored comparisons in the weak sampling argument, 3,102 common shifted tuples with multiple shifts and 5,661 rejected tuples. The incorrect opposite sign failed in 149 anchored comparisons. The two-tuple test gave 1,166,440 comparisons with the fixed anchor and 6,222,160 tests against translates of $M$. There were 30,189 two-tuple fibers on which the source sets differed. Separately there were 93 checks of weighted sifting using integer multiplicities and all tuples of shifts, including 51 in which both high and low point masses occurred.

One negative control is worth noting. Modulo 5 take $S=Y=\{0,1\}$, $M=\{0\}$, $X=\{0,-1\}$, $W=\{0\}$. The sources $T_0=\{0\}$, $T_{-1}=\{1\}$ have the required row property and give exactly the same shifted tuple of any length. With the first source fixed, one of the two differences $\pm1$ already gives zero success. This shows why a second tuple is useful for the final step. A subgroup modulo 9 supplies a positive control with two common tuples and zero error. The finite checks concern individual inequalities. They cannot establish the asymptotic bound.


**Kernel certificates for the two sampling lemmas.** Compile in order with `.\leancheck.bat -o NAME.olean NAME.lean` for AEBase, AEProb, AEWeak, AEStrong. ShiftRoth.weak_sample proves (5)–(6) under the explicit inequality $2|D_*|e^{-2mB/5}\le |M|/100$ where $D_*\supseteq Y-S$. It only asks for $99/100$ good pairs in each row. ShiftRoth.strong_sample proves the final common pair count and gives an absolute difference at most $18t$ between the two rates at any translate and that translate plus a difference of selected shifts. Its sample condition is $4|D_*|\exp(-m t^2)\le t|M|$. Take $t$ a sufficiently small absolute constant and $m=O(J)$. This version uses the exponential Markov inequality to bound the number of exceptions for the second sample as well, in place of the $L^p$ argument of AD. Both theorems use only propext, Classical.choice and Quot.sound.

