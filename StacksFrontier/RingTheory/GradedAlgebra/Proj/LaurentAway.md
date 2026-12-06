# Integer powers and twists in homogeneous localization

Module `StacksFrontier.RingTheory.GradedAlgebra.Proj.LaurentAway`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative graded `R`-algebra with grading `𝒜 : ℕ → Submodule R A`, and `f ∈ 𝒜 d` homogeneous. `Stacks.GradedLaurent.awayUnit f` is the image of `f` as a unit of `A[1/f]`; the power lemmas (`coe_awayUnit_zpow_eq_mk` and others) write its integer powers as fractions `f ^ a / f ^ b` with `a = k + b` and support denominator clearing. `Stacks.GradedLaurent.twistAway_eq_span_zpow` proves that the degree-`k * d` part `twistAway 𝒜 f d (k * d)` of the localization is the `A₍f₎`-span of `f ^ k`, for every `k : ℤ`. Because `k` can be negative, the proof first multiplies numerator and denominator by a suitable natural power of `f`, then factors off `f ^ k`, leaving a degree-zero fraction.

When `d ≠ 0`, `Stacks.GradedLaurent.linearIndependent_coe_awayUnit_zpow` proves linear independence of all these powers over `A₍f₎`. Clear denominators in a finite relation and multiply by an additional power of `f` to make the relation hold in `A`. The terms now lie in distinct homogeneous degrees and each vanishes by `eq_zero_of_sum_eq_zero_of_injOn`; this makes each coefficient zero after localization, without assuming `f` a nonzerodivisor.

The module docstring announces that for `f` of degree one the powers form a basis and `A[1/f]` is isomorphic to the Laurent polynomials over `A₍f₎`, and that the degree parts exhaust `A[1/f]`; none of these results is in the file. References: Stacks [01ML](https://stacks.math.columbia.edu/tag/01ML), [01M4](https://stacks.math.columbia.edu/tag/01M4).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.2.1 | `linearIndependent_coe_awayUnit_zpow` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GradedAlgebra/Proj/LaurentAway.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 10 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
