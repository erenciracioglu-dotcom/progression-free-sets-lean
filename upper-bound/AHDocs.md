# Verifying the bound with power $1/4$

## Statements

The Lean namespace is ShiftRoth.Pair.Optimize. The statements at the ends of [AHOdd.lean](AHOdd.lean) and [AHInterval.lean](AHInterval.lean) are the targets. Natural logarithms are used throughout.

1. If $G$ is a finite abelian group of odd order $N$, $a\ge10^{80}$ and $|E|\ge 2e^{-a^2}N$, then
\[
         \sum_{z,y\in E}1_E(2z-y)
         \ge N^2\exp(-10^{181}a^8(\log a)^3).
\]
2. For every integer $n\ge100$, every $A\subseteq[1,n]$ such that $x+y=z+z$ in $A$ implies $y=z$ satisfies
\[
         |A|\le n\exp\left(1-10^{-208}\left(\frac{\log n}{(\log\log n)^3}\right)^{1/4}\right).
\]

The left side in the first statement counts ordered triples including the diagonal. To obtain [AHproof](AHproof.md) (1), take $a^2=\max(10^{160},\log(2N/|E|))$. The second statement has no density hypothesis. The coefficient is chosen to simplify the proof. The estimate becomes nontrivial only at very large $n$.

## Replay instructions

On the research PC run `python -I AHreplay.py --export --jobs 5` in this directory. On another machine use the matching Lean 4.36.0 and Mathlib checkout and run `lake env python -I /path/to/AHreplay.py --lake --export`. The script copies just the dependencies of AHInterval.lean into a new directory, identified from project imports. All old project objects are excluded. It builds, checks the axiom reports, exports the proofs of the two named targets with their transitive dependencies, and checks the export. Omitting `--export` gives the source build and axiom checks alone.

## What to read

[AHproof.md](AHproof.md) is the mathematical argument. The proof of the seed is shared with [AE](AEDocs.md). The proof also uses the Bohr set and Fourier libraries in AE and AF, the counting of copies with varying source sizes in AG and the initial large moment of [AC §§3–4](ACproof.md). The import graph includes earlier sampling arguments that the new proof does not invoke. The targeted export includes the declarations actually needed by the final statements.

| Modules, all names prefixed by AH | Contents |
|---|---|
| Base, Quad | Convolutions, bounded probability masses, inner products, quadratic comparison |
| Score, Math, Start, Opt, Delete | Variational argument, comparison with the seed, impossibility of growth and stability on deleting one point |
| Select, Round, Sift, Fine | Soft weights in sifting, rounding both sides and lifting with multiplicities |
| Plane, Prices, Charge, Indices | Parameters, sampling lengths, rate of change of log sizes, total charge for shifts |
| Weak, Sources, Narrow, Ban, Catch, One, Run | One-sided tests on the smaller domain, fixed anchor, growth contradiction and passage to the next level |
| Overlap, Meet, Result | Intersection counts, stability under translation and the full sampling estimate |
| Precision, Accuracy, Signal, Take, Best, Found | Fourier transfer and density increment from the maximizing property |
| Sizes, Control, Seed, Gain, Step | Local Chang argument, conversion to an increment on a regular Bohr set |
| Volume, Global, Odd, Interval | Accounting over all increments and the two stated theorems |

## Details specific to the formal argument

The variables $L=a^2,\ q=\log a,\ D=10^{80}L^2$ are fixed, with $a\ge 10^{80}$. In AHproof the notation $R$ is used for $\log L=2q$. The formal estimates use $q$ in its place. Lean uses **sums** on the ambient group. The ambient window has cardinality $b$. The smoothed $h$ has mass one and $b h$ is the function of the paper. Thus the kernel is $b\sum_x h(x+d)h(x)$. The optimization allows any such nonnegative $h$ for which every translated uniform average is bounded by some translate of the same average of the original probability mass. This property is called Blend and is preserved by smoothing. Also $g$ can be any number in $[1,L]$ bounding $\log\max_x b h(x)$ from above.

Instead of compactness, best_exists takes a choice within 1 of the supremum and then an exact maximizer over finite sets at fixed $h,g,t$. The latter is used in pointwise. The score uses $\log |P|$ with a constant offset removed and a real parameter $t\ge0$ for the enlargement of the ambient set. It penalizes $t$ enough to keep all points in the given window, even after the growth test. The room estimate allows $t+1\le 10L^6$.

In sifting, round_weight filters first on row losses and then on column losses to obtain large ordinary sets. The weak test uses the smallest column source for its uniform exception tolerance. Write $T=D/(10^{13}(s+q))$. The levels halve $K$ starting at $D/100$, down to $T/2<K\le T$. Use $v=sK/(10^4D)$, $B=K/(10^{36}(g+q)(1+1/v))$. These are the parameters of AHproof (11) with $q$ as above. To cover all remaining losses to the sources, use
\[
   \frac{KT}{10^{17} D}+\frac{T(1+\log K)}{10^{15}q}.
\]
At the first level the log size ratio $C$ is bounded both by $10Dq$ and by $10Dg$. This permits charging $1000 C^2/B\le 10^{54}D g q^2$ there. At later levels the per-level cost is at most $10^{48}D g q$. The resulting sample theorem bounds the log inverse density of the shifts by $10^{136}L^2 q^2 g$.

The formal Fourier argument uses $\eta=sT/D$. Averaging the shifted vectors first preserves a fraction at least $1-80\eta$ of their squared norm. For the set of shifts $Z$ and the final regular Bohr set $V$ one has for every character
\[
    2|\widehat{\mu_Z}|^2\le |\widehat{\mu_V}|^2 + 1+2\eta .
\]
To improve phase precision after the local Chang estimate, first shrink the radius by $a^2$ and use the geometric sum for small multiples of each point. This costs $O(\log a)$ in log inverse radius. Parseval gives retention of at least $1-162\eta$ after averaging by $V$. The lemma earn proves a density gain of at least $1.001\exp(\max(1,g/2)/100)$ on $A$.

The triples bound has a complete proof from the oddness assumption and density hypothesis. The fixed-length comparison beginning at $k=17$ uses an external lower bound for $r_{17}$ and is not asserted in the Lean files.

## Clean verification

The [clean replay](AHverify.log) on 14 December 2026 UTC in [AHclean_20261215_015813_516079](AHclean_20261215_015813_516079) passed. The directory name uses local time. Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, built 144 modules with 13,049 lines, 121 reported axiom lists and zero warnings. Both targets depend only on propext, Classical.choice and Quot.sound.

* The [source manifest](AHclean_20261215_015813_516079/sources.sha256) has SHA-256 `6394617597e88a2d0ae88dac662b638df41d304d604b66075e2ee8c6dce1ad1d`.
* The 232,476,081-byte export from `leanexport AHInterval -- ShiftRoth.Pair.Optimize.odd_group ShiftRoth.Pair.Optimize.interval` has SHA-256 `ed281d55bed804a29a0a8c92b20a461219726c7093e96764a58934d64954d310`.
* Both Lean checker binaries accepted this export with `--from-export`. The [independent kernel run](AHclean_20261215_015813_516079/lean4lean.log) using `lean4lean --import` checked 35,401 declarations. The complete replay took 457 seconds.

The first build in AHreplay.log compiled everything but failed a script check using a superseded name. AHverify.log records the full replay after updating the names in the script.

