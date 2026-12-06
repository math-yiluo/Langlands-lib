# Restricting scalars in graded divided power algebras

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.ScalarRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `M` be an `R`-algebra graded by `𝒜 : ℕ → Submodule R M`, and `S` a commutative ring with an `S`-algebra structure on `M`, an `S`-module structure on `R` and `IsScalarTower S R M`.

`restrictGrade S 𝒜` reads each `𝒜 i` as an `S`-submodule with the same elements (`mem_restrictGrade`). The instances `instGradedAlgebraRestrictGrade` and `instIsStrictlyGradedCommRestrictGrade` carry over the grading and strict graded commutativity; for the latter, both signs `(-1) ^ k • z` are computed as `(-1) ^ k * z` in `M`. `mem_evenPart_restrictGrade` and `mem_positiveEvenPart_restrictGrade` say that the even and positive even parts keep their elements, since restriction of scalars preserves suprema of submodules. Hence a divided power structure `γ` gives `DividedPowerStructure.restrictScalars S γ` on the restricted grading, with the same operations (`restrictScalars_dpow`).

Taking `S = ℤ` lets every ring homomorphism be used as an algebra homomorphism. Stacks Project Tag 09PG.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/ScalarRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
