# Vanishing for quasi-coherent modules on a rational surface modification

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.QuasicoherentCohomologyExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the rational singularity situation f : X → Spec A, two theorems give the two vanishings of [Stacks, Tag 0B4X]. `isZero_cohomology_of_notMem_zero_one_unconditional`: for any quasi-coherent module F on X, Hᵖ(X, F) is zero for p outside {0, 1}. `isZero_cohomology_one_of_globallyGenerated_unconditional`: if F is quasi-coherent with a family of global sections generating it as a sheaf of modules, H¹(X, F) is also zero. The statements use the integer-indexed derived global-sections model. The first vanishing comes from negative-degree vanishing and, above degree one, from the bound one on the dimension of the fibres of f over the affine base; the second uses the surjection from a sum of copies of the structure sheaf, the vanishing of H¹(X, 𝒪_X), and the vanishing of H² of the quasi-coherent kernel.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/QuasicoherentCohomologyExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalSingularitySituation.isZero_cohomology_of_isQuasicoherent`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
