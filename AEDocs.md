# Checking the upper-bound proof in Lean

Use `python -I AEreplay.py --export` in this folder on the research PC. The script creates a fresh folder from source files only and compiles in dependency order with Lean 4.36.0 and the same Mathlib build as leancheck.bat. Without `--export` it stops after the source build and checks of the axiom lists. For an individual file the command has the form `.\leancheck.bat -j2 -o AEBase.olean AEBase.lean`. The project namespace is ShiftRoth. The versions of the definitions in the source are authoritative.

## Clean replay

On 14 December 2026, `python -I AEreplay.py --export` created `AEclean_20261214_234507_693675`. [AEreplay.log](AEreplay.log) records Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. All 50 modules (5,316 lines) compiled without warnings. There were 39 different axiom reports. The two conclusions each use only propext, Classical.choice and Quot.sound. The source hash list [sources.sha256](AEclean_20261214_234507_693675/sources.sha256) has SHA-256 `7d06cd2730b005f9554c4386a1b4102debc628b4a742a103569fad4afbc6c9f9`.

A second check used `leanexport AEInterval -- ShiftRoth.odd_group ShiftRoth.interval`. Its 226,921,354-byte dependency closure, SHA-256 `624598d3351367f637b0b9fce98d6b9e6c0c75b8ad054c6c52f58abd4e00e214`, passed the default and paranoid Lean kernels via `--from-export`. [Lean4Lean](AEclean_20261214_234507_693675/lean4lean.log) independently accepted the export using `--import`, checking 35,299 declarations. All three binaries came with the local Lean toolchain. This verifies the formal theorems. It does not provide independent human review of the choice of statement or establish priority.

On another machine with the matching Mathlib checkout, run `lake env python -I /path/to/AEreplay.py --lake --export` from that checkout. The script derives project dependencies from AEInterval.lean. It requires no project .olean files and creates a new directory for each invocation.

## Normalizations

* size is cardinality cast to the reals, avg is the arithmetic mean on a finite set, and pairSum uses ordinary double summation.
* mass is probability **mass** on the group. A mass function sums to one for a nonempty set. In the notes $\mu_A$ instead has mean one. Accordingly the scalar $b$ in corr is the absolute cardinality of the reference set and the inner sum uses counting measure. The two versions give the same $F$.
* Paid $x\,y\,c$ means $x\le e^c y$. Negative costs represent gains.
* The logarithmic parameter $L$ can be enlarged to at least 100. Scale $L\,a$ records $a^2=L$ and $a\ge10$. The input $\beta$ satisfies $\beta\ge e^{-L}$.

## Sampling and restart certificate

The following files suffice to prove ShiftRoth.full_sample.

| Compile in order | What is checked |
|---|---|
| AEBase, AEProb | Averages, a counting lemma for common images, exponential bounds for samples with replacement |
| AEWeak, AEStrong | Weak guarantee from a common shifted tuple and strong guarantee from common pairs of tuples, with the correct sign for the shifts |
| AESiftCore, AECorr, AESift | Sifting and pruning, with repeated labels on one side, and the symmetric sifting lemma |
| AEWeights, AEMove | Concentration of a significant part of the sums in a small set, or growth by weighted sifting |
| AELoss, AETransfer, AEPeriod, AELevel | Constants and costs, translated test averages, repeated changes of sample size |
| AERound, AEState, AEStage | Growth, loss in threshold, geometric containment and termination in one stage |
| AEWindows, AEInit, AEBudget, AERestart | Localization, initialization by a mean, payment for restarts, and the output of the entire sampling argument |

In AELevel the parameter $k$ (unrelated to progression length) starts at $R$ and halves until $1\le k\le2$. Thus the $a_i$ of AEproof §3 are $k^2$, starting at $R^2$ and divided by 4. This version has total loss in the logarithm of the source size at most $40R^2$ per round before sifting. The larger initial value is harmless since $R\le L$. The inverse density bound for the shifts at level $k$ is $\exp(100JH/k)$, where $HR=20J$. The budget for stage $s$ uses $R=1+\sqrt L/s$ and $J=10^{20}L^2$.

AERestart.lean states the input geometry explicitly as Band. A seed of relative density at least $\exp(-10^{14} L^2)$ has self-correlation at least $1.03$. The theorem gives nonempty $Y,M,Z$, a level set $S$, and $\sigma\ge1.03\, e^{(s-1)/2}$ with
\[
 \mathcal E(Y,Y),\mathcal E(M,M)\le2\sigma,\quad
 F|_S\ge0.995\sigma,\quad
 \forall y\in Y,\quad\Pr_{z\in M}(y-z\in S)\ge0.9999.
\]
The change in that last probability averaged over $Y$ at an arbitrary translate, under a shift in $Z-Z$, is at most $18/10^7$. The shift set has logarithmic cost at most $10^{63}a^7 s$ relative to the indicated $Q_i$, where $i+1\le s$. The large numerical constants are for convenience.

All twenty files in this section compiled. The reported axioms of full_sample are propext, Classical.choice and Quot.sound. This theorem covers the sampling argument, with the high-moment input, Bohr geometry, spectral smoothing and final density iteration separate.


## Moment input

After the files above compile AEGram, AEAmplify, AEPads, AELift and AESeed. The main result is ShiftRoth.few_to_ready. The large-moment argument in this certificate does not use Fourier analysis. For an integer moment $p$, raise a scalar product of two rows to power $p$ by multiplying each row along a tuple of $p$ coordinates. The double sum of the cross terms of the resulting vectors is at most half the sum of the two corresponding squared lengths. With the rows given by translated copies of a balanced real function, both squared lengths are the desired difference moment. This also shows positivity of the odd difference moments. For $c=0.999$, positivity propagates to the mixed averages of $F^n(c+F)^m$ by the recurrence in AEAmplify. Increasing $m$ by four gives at least $3.9$ times the mixed average with $n$ increased by one. This proves the amplification in AC §3 with explicit constants.


## Smoothing and the local spectrum

AEFourier, AEWalk, AEMix and AEBound derive the smoothed increment from Ready and an explicitly stated hypothesis ApproxSpec. The proof uses finite Fourier inversion and Parseval, followed by ten difference-averaging steps. Outside the half-spectrum these cost a factor at most $4^{-10}$. The estimates in AEMix and AEBound give an increment of at least $0.992\sigma$.

AEPeak, AESigned, AEProduct, AEGreedy and AEStable make this hypothesis available without a global spectrum assumption. The greedy rule adds a character if some point is small on all previously chosen characters and on the half-spectrum of $W$ but still violates the target estimate. Evaluating signed products at the same point shows relative dissociativity. A finite product of nonnegative factors then bounds the number of additions. The reference measure is the sum of a uniform point in an enlarged set and $m$ independent uniform points in $W$. The Room hypothesis ensures it has mass at least the reciprocal enlarged volume at each point of $Z$. AEStable gives the required control of the spectrum of $W$ by translation.

AEBall and AECover implement chordal Bohr sets. For $r\le1$ the total size divided by ball size is at most $(11/r)^{2|\Gamma|}$, and the ratio at radii $2r,r$ is at most $100^{|\Gamma|}$. The proof partitions both components of each complex coordinate into intervals of length $r/2$. AERegular chooses a radius between $r/2$ and $r$ with relative growth at most $1+10^{-8}$ under simultaneous enlargement and shrinkage by the fraction $1/(4\cdot10^{11}(|\Gamma|+1))$. This fixed tolerance suffices throughout.


## Geometry and density iteration

* AEThin uses rank at most $10^{90}a^9$ and narrows the radius by a factor between $a^{-300}/2$ and $a^{-300}$. Such a step costs at most $301\log a$ in the log of the inverse radius. AELadder verifies Band for successive pairs of these steps. Each level uses $Q_i=D_{i+2}$, independent of $s$.
* AEControl applies local_chang with the enlarged $Q_i$ for the ambient space, one thin step for $W$, one more to get the new radius, and a final regularization after adjoining the new characters. It adds at most $10^{66}a^7s$ characters. AEHom pulls characters back by the inverse of doubling. This produces precisely the doubled Bohr set with no change in rank or radius.
* AEGain proves local_gain, including the Fourier increment. AESlice proves the common-center argument for the two windows. AECount handles counts of progressions under restriction, translation and normalization. The lemma many pays for all losses if the triple count exceeds the threshold. AEStep combines these results into the alternative of a density increment or a lower bound for the raw number of triples.
* AEVolume prices the volumes of the terminal windows. AEGlobal proves supersaturation by induction on the number of increments, starting with the empty frequency set and radius 1. At cumulative stage cost $t$, the density is at least $2\exp(-L+t/100000)$. Thus $t\le100000L$. The rank is at most $10^{66}a^7t$, and the log of the inverse radius is at most $2400t\log a$. Multiplying these bounds gives $O(a^{11}\log a)$ in the final volume estimate. Since every increment adds at least 1 to $t$, this alternative cannot continue forever.
* AEOdd constructs the doubling automorphism and states the theorem with an odd-order hypothesis. AEEmbed uses the cyclic group of order $2n+1$ to avoid wraparound of sums from $[1,n]$. AEInterval inverts the bound. Its larger Lean recursion limit is for elaboration of real powers and large numerical constants. The project uses no native evaluation axioms.

## Exact conclusions

The statements below are the conclusions of the actual theorems. Logarithms are natural.

1. **ShiftRoth.odd_group** in AEOdd. For any finite abelian group of odd order $N$, $a\ge10$ and $E$ of density at least $2\exp(-a^2)$,
   \[
    \sum_{z,y\in E} 1_E(z+z-y)\ \ge\ N^2 \exp(-10^{102}a^{11}\log a).
   \]
   The diagonal is included. In particular use $a^2=\max(100,\log(2/\alpha))$ for density $\alpha>0$.
2. **ShiftRoth.interval** in AEInterval. Let $n\ge100$ and $A\subseteq\{1,\ldots,n\}$. Suppose $x+y=z+z$ in $A$ implies $y=z$. Then
   \[
    |A|\le n\exp\left(1-\frac{(\log n/\log\log n)^{2/11}}{10^{22}}\right).
   \]
   This formulation gives the numerical constants for all $n$ in the range, including values for which the trivial bound is stronger. The condition excludes precisely nonconstant three-term arithmetic progressions. There is no restriction on the parity of $n$.

