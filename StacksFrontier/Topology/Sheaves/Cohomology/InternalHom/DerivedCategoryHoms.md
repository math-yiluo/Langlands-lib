# Additivity of the slice-site comparison for modules on an open

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedCategoryHoms`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file holds one instance, `sheafOfModulesEquivOver_functor_additive`: for a space X in `TopCat.{u}`, an open U ⊆ X and a sheaf of rings O on X, the functor of Mathlib's equivalence `U.sheafOfModulesEquivOver O`, from modules over the restriction of O to the slice site `Opens X / U` to modules on the open subspace U, is additive. The proof is `rfl` on sums of morphisms, since the functor does not change the underlying maps of sheaves.

The module docstring describes the identification H⁰(Γ(U, SheafHom^•(L, I))) = Hom_{D(𝒪_U)}(L|_U, I|_U) for a K-injective complex I (Tag 0A8R) and the restriction of complexes to an open subspace; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategoryHoms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.mapHomologicalComplex_restrictComplex`, `Stacks.SheafOfModules.mapHomologicalComplex_restrictComplex_shiftZero`, `Stacks.SheafOfModules.restrictComplexToSubspace`, `Stacks.SheafOfModules.sheafHomComplexHomologyEquivDerivedCategory`, `Stacks.SheafOfModules.sheafHomComplexHomologyEquivDerivedCategory_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
