# An upper bound for 3-AP-free sets with exponent 2/11 (Lean-verified)

**Status: computer-verified in Lean 4; not yet reviewed by a human expert.**

Archived version v1.0: [doi.org/10.5281/zenodo.25213600](https://doi.org/10.5281/zenodo.25213600)

## The result

Main theorem `ShiftRoth.interval` in `AEInterval.lean`:

```lean
theorem interval (n : ℕ) (hn : 100 ≤ n) (A : Finset ℕ)
    (bd : A ⊆ Icc 1 n) (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+y=z+z → y=z) :
    (A.card:ℝ) ≤ (n:ℝ) * exp (1 - (log (n:ℝ)/log (log (n:ℝ))) ^ ((2:ℝ)/11) / 10^22)
```

In words: if a set A ⊆ {1, …, n} contains no nontrivial three-term arithmetic progression, then

  |A| ≤ n · exp(1 − c · (log n / log log n)^(2/11)),  with c = 10⁻²² (natural logarithms).

The hypothesis `x + y = 2z → y = z` excludes exactly the nonconstant progressions x, z, y.
The constant is not optimized, so the bound is only nontrivial for astronomically large n; the point is the exponent.

For comparison, the best published bound we know of is Raghavan (arXiv:2603.27045, v3), with exponent 1/6 (up to a log log factor). This result improves the exponent from 1/6 to 2/11. A companion theorem `ShiftRoth.odd_group` (`AEOdd.lean`) gives the corresponding count of three-term progressions in odd finite abelian groups.

## Verification

- 50 Lean files, 5,316 lines, Lean 4.36.0, Mathlib commit `fc4f59e5…` (pinned in `lakefile.lean`).
- `#print axioms` for both main theorems reports only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom.
- The proof was rebuilt from source in a clean directory twice, independently (by the model that wrote it and by a second AI system, see below), with 0 warnings. The exported declaration closure was also accepted by `leanchecker`, its paranoid mode and Lean4Lean (35,299 declarations).
- `sources.sha256` lists the SHA-256 of every source file; `version.txt` and `checks.txt` record the build.

To build:

```
lake exe cache get
lake build
```

The axiom report for `odd_group` and `interval` is printed while `AEInterval.lean` compiles.

## How it was produced

This is AI-generated mathematics. Please read it with that in mind.

- **Mathematics and Lean proof:** GPT-6.3 Astra (OpenAI), running unattended in persistent-reasoning mode, December 2026.
- **Independent rebuild and statement check:** Claude Opus 5.5 (Anthropic).
- **Project direction and publication:** Faruk Eren Çıracıoğlu, Independent Researcher, Türkiye.

The argument builds on Kelley–Meka (arXiv:2302.05537), Bloom–Sisask (arXiv:2302.07211, 2309.02353) and Raghavan (arXiv:2603.27045): sifting, almost-periodicity, and density increments on Bohr sets. The new ingredient is a multi-level sampling scheme with varying accuracy. The written argument is in `AEproof.md` (that write-up describes intermediate versions); the map of Lean modules is in `AEDocs.md`.

## Caveats

- No human expert has checked the argument yet. The Lean check covers the proof, so the main remaining risk is that the formal statement fails to say what is intended. The statement is short and is quoted above in full.
- A literature search found no earlier result with exponent 2/11, but the field is moving fast, and we may have missed something.

Corrections and comments are welcome through GitHub issues.
