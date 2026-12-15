# Constructions (lower bounds)

Two Lean-verified constructions of large sets in {1, …, N} with no long evenly spaced runs.

| Folder | Theorem | Forbidden run | λ | Constant, natural log | Base-2 convention |
|---|---|---|---|---|---|
| `three-term/` | `DropThree.progression_free` (`SFinal.lean`) | 3 terms | 140143/250000 | 2.151832 | 2.584614 |
| `four-term/` | `DropFour.progression_free` (`TFinal.lean`) | 4 terms | 113479/200000 | 2.129224 | 2.557459 |

Each theorem states that there is a constant C > 0 such that, for every N ≥ 1, some T ⊆ {1, …, N} with no nonconstant progression of that length satisfies

  N (ln N)^(1/4) exp(−2 √(2 ln(1/λ)) √(ln N)) ≤ C |T|.

"Base-2 convention" is the normalization used on Terence Tao's optimization-constants page (constant 4c for three terms). The constant C is not computed.

**Trust.** Each final theorem depends on `propext`, `Classical.choice`, `Quot.sound` and one `native_decide`. That is a single large finite integer check, compiled and run by Lean, so it relies on Lean's compiler in addition to its kernel. Two independent numeric programs repeat the same finite check (`Sright.py` / `Sresidue.cpp` for three terms, `Tright.py` / `Tseven.py` for four terms). They agree with each other and with the Lean certificate.

**Rebuild.** `python -I Sreplay.py --numbers` (or `Treplay.py`) rebuilds every Lean file in order, checks the axiom reports, and reruns both numeric programs. The scripts were run on Windows with Lean 4.36.0 and the Mathlib commit in `../lakefile.lean`. The helper scripts `leancheck.bat`, `Dcompile.bat` and `build.bat` assume `lake`, a built Mathlib in the repository root, and (for the C++ check) the MSVC compiler. Adapt them to your setup.

**Credits.** The constructions build on Elsholtz and Roth (arXiv:2611.40206) and on LaVerdi's auxiliary "apex notch" construction (public PROOF_COMPLETE.md in alexanderlvdi/baku-verified-results). Written guides: `STproof.md`.
