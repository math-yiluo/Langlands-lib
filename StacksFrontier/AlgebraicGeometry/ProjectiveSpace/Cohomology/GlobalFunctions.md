# Global functions on projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.GlobalFunctions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R and any n ≥ 0, `bijective_coeffToGlobalSections` proves the coefficient pullback R → Γ(ℙⁿ_R, 𝒪), along the structure morphism of ℙⁿ_R = Proj R[T₀, …, Tₙ], bijective. `twistCohomologyZeroIsoGlobalSections` identifies zeroth cohomology of the zero twist with global functions by left exactness and the zero-twist isomorphism. `twistCohomologyZeroIsoCoeff` identifies the same module with degree-zero polynomials, hence with R.

The resulting `globalSectionsLinearEquivCoeff` is linear for the coefficient pullback action. `bijective_of_addEquiv_smul` upgrades this rank-one module calculation to bijectivity of the actual ring map: the image of 1 under the additive equivalence is a unit, by transferring multiplication and using surjectivity. The result uses neither a field nor a Noetherian assumption.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/GlobalFunctions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.coeffRingEquivGlobalSections`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
