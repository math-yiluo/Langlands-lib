# The cohomology presheaf of the structure sheaf under open restriction

Module `StacksFrontier.AlgebraicGeometry.Cohomology.OpenImmersion.StructureSheafCohomologyPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : Y ⟶ X`, `structureAbelianSheafRestrictionIso` identifies the restriction along `f.opensFunctor` of the abelian sheaf underlying `𝒪_X` with that underlying `𝒪_Y`; its component over `U` is `f.appIso U : Γ(X, f(U)) ≅ Γ(Y, U)`. Assuming `HasExt.{w}` for abelian sheaves on `X` and on `Y`, `structureSheafCohomologyPresheafIso` identifies Mathlib's cohomology presheaves `U ↦ Hⁿ(f(U), 𝒪_X)` and `U ↦ Hⁿ(U, 𝒪_Y)` for each `n : ℕ`. It composes the comparison `BiggerSite.cohomologyPresheafRestrictionIso` for restriction of sites with the structure sheaf isomorphism.

`preservesLimitsOfShape_walkingParallelPair_of_preorder` shows that any functor between preorders preserves equalizers; an instance applies it to `f.opensFunctor`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/OpenImmersion/StructureSheafCohomologyPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
