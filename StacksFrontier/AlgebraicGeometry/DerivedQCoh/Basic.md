# Derived equivalence induced by affine sheafification

Module `StacksFrontier.AlgebraicGeometry.DerivedQCoh.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `derivedTildeEquiv` is an equivalence D(R) ≌ D(QCoh(Spec R)), for any chosen models of the two derived categories, obtained by applying the derived-category construction to the affine equivalence between modules and quasi-coherent sheaves. `derivedTildeEquiv_functor` and `derivedTildeEquiv_inverse` identify its functor and inverse as those induced by associated sheaf and global sections. The instance `tildeEquiv_functor_additive` gets additivity of the associated-sheaf functor with quasi-coherent target by descent along the faithful inclusion.

For an abelian full subcategory specified by an object property closed under kernels, cokernels and finite products and containing zero, `preservesFiniteLimits_ι_of_finiteProducts` and `preservesFiniteColimits_ι_of_finiteProducts` use preservation of kernels and cokernels to show exactness of inclusion. The affine quasi-coherent inclusion is an instance. With closure under isomorphisms, kernels and cokernels, `prop_homology` shows cohomology stays in the subcategory for a complex whose terms lie there, by writing homology as a cokernel into a kernel. The equivalence here targets the derived category of quasi-coherent sheaves, not the full subcategory of the derived category of all sheaves with quasi-coherent cohomology. The predicate for complexes with quasi-coherent cohomology, the functor into the derived category of all sheaves of modules, their lemmas and the triangulated structure on the equivalence, listed in the module docstring, are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06Z0](https://stacks.math.columbia.edu/tag/06Z0) | `derivedTildeEquiv` | the tilde edge: D(A) ≌ D(QCoh(𝒪_X)) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedQCoh/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 9 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.DerivedQCoh.IsDQCoh`, `Stacks.DerivedQCoh.derivedQCohι`, `Stacks.DerivedQCoh.instCommShiftDerivedCategoryFullSubcategorySheafOfModulesOpensCarrierCarrierCommRingCatSpecRingCatSheafIsQuasicoherentDerivedQCohιInt`, `Stacks.DerivedQCoh.instCommShiftDerivedCategoryModuleCatCarrierFullSubcategorySheafOfModulesOpensCarrierCarrierCommRingCatSpecRingCatSheafIsQuasicoherentFunctorDerivedTildeEquivInt`, `Stacks.DerivedQCoh.instIsTriangulatedDerivedCategoryFullSubcategorySheafOfModulesOpensCarrierCarrierCommRingCatSpecRingCatSheafIsQuasicoherentDerivedQCohι`, `Stacks.DerivedQCoh.instIsTriangulatedDerivedCategoryModuleCatCarrierFullSubcategorySheafOfModulesOpensCarrierCarrierCommRingCatSpecRingCatSheafIsQuasicoherentFunctorDerivedTildeEquiv`, `Stacks.DerivedQCoh.isDQCoh_Q_obj`, `Stacks.DerivedQCoh.isDQCoh_of_iso`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
