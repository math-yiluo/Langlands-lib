# The stalk of a dualizing module

Module `StacksFrontier.AlgebraicGeometry.Duality.DualizingModuleStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be locally Noetherian, and let `ω` be a quasi-coherent module sheaf which, when placed in some degree, is a dualizing complex. The theorem `Stacks.Duality.isDualizingComplex_single_stalk` proves that `ω_x` placed in degree zero is a dualizing complex over `𝒪_{X,x}` at every point, with D(𝒪_X) at any model `HasDerivedCategory.{w}` and the derived category of `𝒪_{X,x}` at `HasDerivedCategory.standard`.

On an affine neighbourhood the sheaf comes from a dualizing module over the ring of sections. Its stalk is the localization of that module at the prime of the point. The ring-level dualizing-complex property survives derived localization, and exactness of localization places the localized module in degree zero. The comparison `Stacks.Duality.mapDerivedCategorySingleZeroIso` supplies this last step for any additive functor between module categories preserving finite limits and colimits.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
