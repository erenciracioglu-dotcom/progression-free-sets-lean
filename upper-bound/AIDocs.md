# Lean verification of the bound with one iterated logarithm

## Targets

The mathematical proof is in [AIproof.md](AIproof.md). The Lean namespace is `ShiftRoth.Pair.Optimize.Levels`. All logarithms are natural.

* [AIOdd.lean](AIOdd.lean), theorem `odd_group`. Let $G$ be a finite abelian group of odd order $N$. For any $a\ge10^{450}$ and $E\subseteq G$ with $|E|\ge 2\exp(-a^2)N$,
\[
         \sum_{z,y\in E}1_E(2z-y)
          \ge N^2\exp(-10^{541} a^8\log a).
\]
The integer count on the left includes the diagonal. Taking $a^2=\max(10^{900},\log(2N/|E|))$ gives AIproof (1).
* [AIInterval.lean](AIInterval.lean), theorem `interval`. For all $n\ge100$ and all $A\subseteq[1,n]$ for which $x+y=z+z$ with $x,y,z\in A$ implies $y=z$,
\[
        |A|\le n\exp\left(1-10^{-1038}
               \left(\frac{\log n}{\log\log n}\right)^{1/4}\right).
\]
The coefficient was chosen for convenience in the proof. The conclusion improves on the trivial bound only at extremely large $n$. These two statements cover the upper bounds. The comparison with $k\ge17$ in AIproof uses Rankin's lower bound separately.

## How to reproduce

On the project PC run `python -I AIreplay.py --export --jobs 5` from this directory. Elsewhere, with matching Lean 4.36.0 and Mathlib, use `lake env python -I /path/to/AIreplay.py --lake --export`. For a source build and checks of reported axioms alone, omit `--export`. The script creates a fresh directory and recursively copies just the project source dependencies of AIInterval.lean. It compiles from source, checks the axiom reports, exports both target declarations and their dependencies, and runs the two Lean checker binaries and Lean4Lean.

## Map of the proof

The table lists local modules by the part after AI. The argument also imports earlier files, particularly AE for the Bohr sets and initial sifting, AF for Fourier analysis, AG for representing a mixture of differently sized sets by a uniform finite sample and AH for sifting bounded functions. Some earlier proofs are present in the source import graph although their statements are not needed. The exported declarations are selected by dependency on the two named theorems.

| Modules | Purpose |
|---|---|
| Math, Score, Start, Opt, Delete | Bounded score, two stages of maximization, constraints on self-correlation, pointwise lower bound |
| Choose, Cap, Stop | Least maximum at each accuracy, its lower bound and choice of stopping index |
| Plane, Prices, Wide, Thin, Charge | Parameters, one preliminary round, geometric sequence of widths, total costs |
| Variance, Indices, Stable | Loss of squared norm under a contraction, sifting parameters, transfer to subsets |
| Sources, Narrow, Ban, Catch, One | High-probability tests, common tuples, growth contradiction, one full round |
| Run, Meet, Signal, Take, Earn, Result | All rounds, intersections, Parseval, preservation of correlation and gain in density |
| Sizes, Accuracy, Control, Found, Seed, Gain | Choice of rank and radius, initial large moment, conclusion on a regular Bohr set |
| Step, Volume, Global, Odd, Interval | Alternatives, size bounds, iteration and terminal statements |

## Conventions and details

Lean uses sums on the group, with $b$ the window cardinality. Each $h$ in the code has mass one, so $bh$ corresponds to the function in the paper. The kernel is $b\sum_x h(x+d)h(x)$. The `Blend` property says that for every translated uniform average of $h$ there is some translation with at least as large an average of the original probability mass. It also specifies nonnegativity and total mass. This holds for the initial function and is preserved by further averaging. The proof allows any $h$ with this property, and any $1\le g\le L$ bounding $\log\max_x bh(x)$ from above.

With $L=a^2$ and $D=10^{300}L^2$, `best_exists` first picks a choice within one unit of the supremum and then maximizes exactly over all subsets at fixed $h,g,t$. This last step permits the pointwise deletion argument. The parameter $t$ is real, indexing an enlargement sufficient for one more pair of shifts. The variable $z$ satisfies $z\ge11/1000$. The stopping index $m$ of AIproof is $n+1$ in `stopping` and `run_levels`. The parameter `idx i` is $10^{16i}$, $J=10^{64}g_n$ and $R=10^{16(n+1)}$.

For a round at $r=\mathrm{idx}\ i$ the quantity
\[
       T/10^{12}-T/(10^{14}r)
\]
bounds the cumulative log size costs to the sources at the start of the round. The corresponding bound for the log loss in shifts is
\[
        10^{120}DJ\left(1+\frac{r}{10^{16}R}\right).
\]
Each such bound at $10^{16}r$ covers the entire preceding cost and the next round. After the last round the proof uses $T/10^9$ and $10^{121}DJ$ respectively. This avoids limits or an unbounded sum over the number of accuracies.

The lemma `sample` gives a shift set of log cost at most $10^{490}L^2g_n$ and a phase error $e=sT/D=10^{-13}/R$. The proof uses $1\le10^{13}Le$, which suffices for the radius cost. Averaging translated vectors on the shift set preserves at least $1-80e$ of their squared norm. Parseval gives retention of at least $1-162e$ after the final Bohr smoothing. This is enough for the defining property of $g_n$. In particular `earn` proves a density gain on $A$ of at least $1.001\exp(\max(1,g_n/2)/100)$. These arguments use only finite sets and real inequalities. The parameters `exponentiation.threshold` and `maxRecDepth` are increased in some files to permit proofs with large powers of ten.

The supplementary script `python -I AIcheck.py` checks the contraction calculation on finite cyclic groups up to order 15 using rational arithmetic and tests numerical parameters with decimal arithmetic. See [AIcheck.log](AIcheck.log). Omitting the distance term gives 13,206 failed inequalities among the 23,176 contraction tests. These tests do not enter the Lean proof.


## Clean verification

On 14 December 2026 UTC the [replay](AIverify.log) in [AIclean_20261215_024036_964084](AIclean_20261215_024036_964084) passed. The directory name uses local time. Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, built 151 modules with 13,439 lines and 132 reported axiom lists. It emitted no warnings. Both targets depend only on propext, Classical.choice and Quot.sound.

* The [source manifest](AIclean_20261215_024036_964084/sources.sha256) has SHA-256 `95b47aac6759c8bd439f84548b62f4b14cd94fb0f91977cf1b0f68902e6722b5`.
* The 232,903,252-byte export has SHA-256 `46d6aa1087294dea213a9f42434592250498c5016c7e888f318782a98393f26d`.
* Both Lean checker binaries accepted the targeted export. The [independent run](AIclean_20261215_024036_964084/lean4lean.log) with `lean4lean --import` checked 35,476 declarations. The full replay took 456 seconds.

A further [combined verification](AJproof.md) includes both upper bounds and Rankin’s classical construction. Its final theorem `RankinAP.ratio` compares $r_3$ to every length from 17 onwards.
