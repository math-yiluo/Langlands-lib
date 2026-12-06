# Reading a Tate resolution as a dg-algebra resolution

Module `StacksFrontier.RingTheory.Dualizing.TateDifferentialGradedResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be an `R`-algebra and `A` an `R`-algebra graded by `𝒜 : ℕ → Submodule R A` with a differential `d` of degree `-1`, and `ε : A →ₐ[R] S`. Reading homological degree `n` as cohomological degree `-n` gives the differential graded algebra `regradedDifferentialGradedAlgebra 𝒜 d`; `S` in degree zero is `DifferentialGradedAlgebra.degreeZero R S`.

## Main definitions and results

- `DividedPowers.TateResolution.regradedAugmentationHom`: if `ε` kills `𝒜 n` for `n > 0` and every `d a`, then `ε` is a homomorphism of differential graded algebras from the regraded algebra to `degreeZero R S`.
- `DividedPowers.TateResolution.bijective_cohomologyMap_regradedAugmentationHom`: if moreover `ε` is surjective, every element of `𝒜 0` killed by `ε` is `d b` with `b ∈ 𝒜 1`, and every cocycle in `𝒜 n` (`n > 0`) is `d b` with `b ∈ 𝒜 (n+1)`, then this homomorphism is bijective on cohomology in every degree.
- `DividedPowers.TateResolution.dgaResolutionOfAugmentation`: under these five conditions, the resulting `Dualizing.DGAResolution R S` (Situation 0BZB).
- `DividedPowers.TateResolution.Resolution.regradedAlgebra` and `DividedPowers.TateResolution.Resolution.toDGAResolution`: the same for a bundled Tate resolution `T : Resolution R S σ φ`, using its own exactness fields.

The proof splits by degree. In positive degrees both sides have no elements (`DifferentialGradedAlgebra.subsingleton_cohomology_of_grading_eq_bot`); in degree `-n < 0` the source is exact (`DifferentialGradedAlgebra.subsingleton_cohomology_of_exact`) and the target is zero; in degree zero, `DifferentialGradedAlgebra.Hom.bijective_cohomologyMap_degreeZero` applies, using that `ε` is already surjective from `𝒜 0` (`DividedPowers.TateResolution.exists_mem_grade_zero_augmentation_eq`) and the exactness at degree zero.

`R`, `S` and `A` lie in one universe, as `Dualizing.DGAResolution` requires.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/TateDifferentialGradedResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.Resolution.toDGAResolutionFin`, `DividedPowers.TateResolution.Resolution.toDGAResolution_E`, `DividedPowers.TateResolution.dgaResolutionOfAugmentation_E`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
