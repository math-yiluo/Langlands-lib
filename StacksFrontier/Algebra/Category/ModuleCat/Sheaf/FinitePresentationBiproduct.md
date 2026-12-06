# Finite presentations of binary biproducts

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationBiproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a site `(C, J)` with abelian-group sheafification, including the weak version and the identification of weak equivalences with locally bijective maps. Given finite presentations `P` and `Q` of sheaves of `R`-modules `A` and `B`, `SheafOfModules.Presentation.biprod` constructs a presentation of `A ⊞ B` by taking disjoint unions of generator indices and relation indices. It assumes the biproducts of `A` and `B` and of the two pairs of free sheaves of generators and relations, and that `J` has sheaf composition along the forgetful functor from rings to abelian groups; `isFinite_biprod` drops the last hypothesis. The theorem `SheafOfModules.Presentation.isFinite_biprod` proves that this presentation is finite, the disjoint unions of finite index types being finite.

In a category with zero morphisms, `CategoryTheory.Limits.isColimitCokernelCoforkBiprodMapOfPresentations` combines two cokernel coforks componentwise when the three biproducts exist and the combined composite is zero. The universal map out is the copairing of the two cokernel descents; uniqueness follows from the two inclusions. The construction `isColimitCokernelCoforkIsoComp` transports a cokernel cofork across an isomorphism at the target of the morphism being cokernelled. `SheafOfModules.Presentation.biprod` is built from the biproduct of the two cokernel coforks, transported along the isomorphisms `free I ⊞ free I' ≅ free (I ⊕ I')` (from Mathlib's `SheafOfModules.freeSumIso`) on generators and on relations.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FinitePresentationBiproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
