# Lean-verified results on progression-free sets (Erdős Problem #142)

**Status: every theorem below is computer-verified in Lean 4 and was rebuilt independently. None has yet been reviewed by a human expert.**

Archived on Zenodo. All versions (always resolves to the latest): [doi.org/10.5281/zenodo.25213599](https://doi.org/10.5281/zenodo.25213599). v2.0 (everything below): [10.5281/zenodo.25229180](https://doi.org/10.5281/zenodo.25229180). v1.0 (exponent 2/11 only): [10.5281/zenodo.25213600](https://doi.org/10.5281/zenodo.25213600).

Notation: r_k(N) is the largest size of a subset of {1, …, N} with no nonconstant k-term arithmetic progression. All logarithms are natural.

## 1. Upper bounds for three-term progressions (`upper-bound/`)

All four theorems have the same hypotheses: `n ≥ 100`, `A ⊆ Icc 1 n`, and `x + y = z + z → y = z` for x, y, z ∈ A. That excludes exactly the nonconstant progressions x, z, y. The theorems differ in the conclusion:

| Theorem (file) | Bound on |A| | Exponent |
|---|---|---|
| `ShiftRoth.interval` (`AEInterval.lean`) | n · exp(1 − (log n / log log n)^(2/11) / 10^22) | 2/11 |
| `ShiftRoth.Pair.Moving.interval` (`AGInterval.lean`) | n · exp(1 − (log n / (log log n)^4)^(1/5) / 10^32) | 1/5 |
| `ShiftRoth.Pair.Optimize.interval` (`AHInterval.lean`) | n · exp(1 − (log n / (log log n)^3)^(1/4) / 10^208) | 1/4 |
| `ShiftRoth.Pair.Optimize.Levels.interval` (`AIInterval.lean`) | n · exp(1 − (log n / log log n)^(1/4) / 10^1038) | 1/4 |

For comparison, the best published bound we know of is Raghavan (arXiv:2603.27045, v3), with exponent 1/6 up to a log log factor. Behrend's construction shows that no exponent above 1/2 is possible. The constants are not optimized: the bounds only become nontrivial for astronomically large n. The point is the exponent. Each file also proves a companion `odd_group` theorem counting three-term progressions in odd finite abelian groups.

## 2. Long progressions versus three-term progressions (`upper-bound/AJ*.lean`)

`RankinAP.gap`, `RankinAP.gap_eventually` and `RankinAP.ratio`: for every k ≥ 17 and all sufficiently large N,

  exp((log N / log log N)^(1/4) / 10^1039) · r_3(N) ≤ r_k(N),

so r_3(N) / r_k(N) → 0. This combines the exponent-1/4 upper bound with a Lean proof of Rankin's construction (`AJ*.lean`). Here r is defined in `WBase.lean`: `r k N` is the largest size of a subset of {1, …, N} with no k-term progression of positive step. For k = 3 it is proved equal to Mathlib's `rothNumberNat`.

## 3. Constructions: lower bounds (`constructions/`)

Explicit large sets with no three-term or no four-term progression. In the base-2 normalization of Terence Tao's optimization-constants page (constant 4c), the constants are 2.584614 for three terms and 2.557459 for four terms. Details, trust model and credits are in `constructions/README.md`.

## Verification

- Lean 4.36.0, Mathlib commit `fc4f59e5…` (pinned in `lakefile.lean`).
- Upper bounds and ratio: `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom. Every final theorem was rebuilt from source in a clean directory by the model that wrote it and, separately, by a second AI system, with 0 warnings. Exports were also accepted by `leanchecker`, its paranoid mode and Lean4Lean.
- Constructions: the standard axioms plus one `native_decide` each, a finite integer check that also relies on Lean's compiler. Two independent numeric programs agree with it.
- `upper-bound/sources.sha256` lists the SHA-256 of every upper-bound source file.

To build the upper bounds and the ratio theorem:

```
lake exe cache get
lake build
```

The axiom reports are printed while the final files compile. For the constructions, see `constructions/README.md`.

## How it was produced

This is AI-generated mathematics. Please read it with that in mind.

- **Mathematics and Lean proofs:** GPT-6.3 Astra (OpenAI), running unattended in persistent-reasoning mode, 13–15 December 2026.
- **Independent rebuilds and statement checks:** Claude Opus 5.5 (Anthropic).
- **Project direction and publication:** Faruk Eren Çıracıoğlu, Independent Researcher, Türkiye.

The upper bounds build on Kelley–Meka (arXiv:2302.05537), Bloom–Sisask (arXiv:2302.07211, 2309.02353) and Raghavan (arXiv:2603.27045): sifting, almost-periodicity and density increments on Bohr sets, with new multi-level sampling and optimization schemes. The ratio theorem uses Rankin's construction (1961). The constructions build on Elsholtz–Roth (arXiv:2611.40206) and LaVerdi's apex-notch construction. Written guides are in `upper-bound/A*proof.md` and `constructions/*/STproof.md`. They describe the arguments, including intermediate versions; the Lean files are authoritative.

## Caveats

- No human expert has checked these arguments yet. Lean checks the proofs, so the main remaining risk is a formal statement that does not say what is intended. The statements are short and are summarized above; please check them against the files.
- These results came in quick succession, overnight. That is a good reason for independent scrutiny.
- A literature search found no earlier results with these exponents or constants, but the field is moving fast, and we may have missed something.

Corrections and comments are welcome through GitHub issues.
