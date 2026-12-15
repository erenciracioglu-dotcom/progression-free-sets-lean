# Verifying the bound with power $1/5$

## Statements

The Lean namespace is ShiftRoth.Pair.Moving. The statements at the ends of [AGOdd.lean](AGOdd.lean) and [AGInterval.lean](AGInterval.lean) are the targets. Natural logarithms are used throughout.

1. If $G$ is a finite abelian group of odd order $N$, $a\ge10$ and $|E|\ge 2e^{-a^2}N$, then
\[
         \sum_{z,y\in E}1_E(2z-y)
         \ge N^2\exp(-10^{143}a^{10}(\log a)^4).
\]
2. For every integer $n\ge100$, every $A\subseteq[1,n]$ such that $x+y=z+z$ in $A$ implies $y=z$ satisfies
\[
         |A|\le n\exp\left(1-10^{-32}\left(\frac{\log n}{(\log\log n)^4}\right)^{1/5}\right).
\]

The left side in the first statement counts ordered triples including the diagonal. To obtain [AGproof](AGproof.md) (1), take $a^2=\max(100,\log(2N/|E|))$. The second statement has no density hypothesis. The coefficient is chosen to simplify the proof. The estimate becomes nontrivial only at very large $n$.

## Replay instructions

On the research PC run `python -I AGreplay.py --export --jobs 5` in this directory. On another machine use the matching Lean 4.36.0 and Mathlib checkout and run `lake env python -I /path/to/AGreplay.py --lake --export`. The script copies just the dependencies of AGInterval.lean into a new directory, identified from project imports. All old project objects are excluded. It builds, checks the axiom reports, exports the proofs of the two named targets with their transitive dependencies, and checks the export. Omitting `--export` gives the source build and axiom checks alone.

## What to read

[AGproof.md](AGproof.md) is the mathematical proof. [AFDocs.md](AFDocs.md) and [AEDocs.md](AEDocs.md) describe the ingredients reused from the earlier certificates, including the normalization. In particular, size is cardinality as a real number, avg is the arithmetic mean on a finite set, mass is uniform probability mass, and Paid $x\,y\,c$ means $x\le e^c y$.

| Modules | Contents |
|---|---|
| AGDrop, AGWeights, AGTune, AGRectangle | The weighted matrix argument with a tunable error. Instead of sorting, keep all columns whose loss against the selected rows is at most $1+20\delta$ in normalized units. The margin above the row cutoff $1+18\delta$ guarantees enough columns. |
| AGTest, AGWide, AGDual | Passing lists for each shift are tested on the two smaller domains. A high probability conclusion for fresh lists at each shift uses fixed test sets from the same anchor. |
| AGRare, AGOpen | Failure to grow gives new rectangles for at least half the shifts. Each new set lies inside its own previous source, so the shift values are unchanged. |
| AGMass, AGGrow | Exact averaging over sources of different sizes. A point of $P_x$ has as many labels as the product of the sizes of all the other $P_u$. Thus the resulting law gives equal mass to each shift. |
| AGBlock, AGRange, AGPower, AGMove, AGRound | Growth of the product of sizes, costs, and control of bad pairs through all levels of a round. The final comparison uses the two lengths in AFTerminal and AFClose. |
| AGLane, AGStage, AGDirect, AGBook, AGRules, AGRestart | Termination at a stage, direct comparison for late stages, summing all stage costs, and final shift set with both energies controlled. |
| AGControl, AGSeed, AGGain | Local spectrum at the smaller cutoff from AF, initial high moment from AE and density increment. |
| AGVolume, AGStep, AGGlobal, AGOdd, AGInterval | Bohr volume, final iteration, odd-order groups and the interval estimate. |

## Parameters in the formal version

Here $L=a^2$, $q=1000(1+\log a)$ and $\delta=1/q$. In stage $s$ use $J=10^{30}L^2$. If $q^2s>L$, go directly to the last comparison. Otherwise set $t^2=L/(q^2s)$ and $H=20J/t$. The level variable $k$ starts at $t$ and halves until $k\le2$. At each level the paper's weak exponent $B_i$ is $k^2$. The parameter called $B$ in Tune is $qk^2$, so the weak threshold is $\exp(-m\delta B)$ and the growth test uses $\exp(-100B)$. Also $K_i=Hk$.

The initial bad fraction is $10^{-12}/q^2$. Writing this as $\nu$, AGRange maintains
\[
            \nu\le\theta,\qquad q\theta+100\nu\log k\le 2\nu q .
\]
This covers multiplication of the current bad fraction by $1+20/q$ at each level. Choose $100H\le mk\le200H$. The inequality $t^2q^2\le L$ supplies both lower bounds on $m$. At most $2000H^2$ in log shift cost is spent per level, and the remaining charge is bounded by $10^{20}H^2(1+\log k)$.

A growth step uses $j=\lceil10^9 qtk\rceil$ and a threshold multiplier $(1-k/(1000t))^2$. A stage costs at most $10^{12}Lqt^2$ in each log source size. The majorant for the total cost up to the start of stage $s$ is
\[
          10^{18} L^2 + 10^{14}Ls + 10^{14}L^2(\log s)/q .
\]
The cost in log shift density is bounded by $10^{90} L^3 q^3 s$. The rank increase is at most $10^{113}L^3 q^3 s$ and the log radius loss at most $30000s\log a$. Because $\sum s\le10^5L$ and $q\le3000\log a$, the final log volume cost is bounded by a constant times $L^5(\log a)^4$.


## Recorded clean run

The clean replay on 14 December 2026 UTC in [AGclean_20261215_010635_363293](AGclean_20261215_010635_363293) passed. The directory name uses local time. Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, built 111 modules with 10,621 lines, 95 reported axiom lists and zero warnings. Both targets depend only on propext, Classical.choice and Quot.sound.

* The [source manifest](AGclean_20261215_010635_363293/sources.sha256) has SHA-256 `02842b660150536e8c1c008d1d99a55fcfb0248be2d0708d4a6e0934b4263169`.
* The 232,625,104-byte export from `leanexport AGInterval -- ShiftRoth.Pair.Moving.odd_group ShiftRoth.Pair.Moving.interval` has SHA-256 `fd1504a9f4b49b1e027b7071ff8e52d0b014ff78611aed27925f18a74869d64e`.
* Both Lean checker binaries accepted this export with `--from-export`. The [independent kernel run](AGclean_20261215_010635_363293/lean4lean.log) using `lean4lean --import` checked 35,473 declarations. The complete replay took 440 seconds.


