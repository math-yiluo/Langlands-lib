# The normalized counit of derived torsion

Module `StacksFrontier.RingTheory.Dualizing.DerivedTorsionCounit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal of a commutative ring `A`, and `RΓ_I` = `Dualizing.derivedPowerTorsion`, local cohomology.

- `Dualizing.derivedPowerTorsionAdjunction`: an adjunction between the derived inclusion of the `I`-power-torsion modules into `D(A)` and `RΓ_I`, chosen from the existence statement `derivedInclusion_adj_derivedPowerTorsion` (Stacks Tag 0A6L).
- `Dualizing.derivedPowerTorsionCounit`: its counit `RΓ_I ⋙ ι ⟶ 𝟭`.
- `Dualizing.derivedPowerTorsionCounit_isCanonical`: this counit satisfies `IsCanonicalDerivedPowerTorsionCounit`: composed with the derived unit of `RΓ_I`, it is the degreewise inclusion of the `I`-power-torsion submodule, read through the comparison map of the derived inclusion.

Both facts come from the choice made in the existence statement.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedTorsionCounit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
