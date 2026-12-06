# Slice extension of presheaves of modules and tensor products

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SliceExtensionTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an object `U` of a category `C` and a presheaf of rings `O`, write `j_U^*` for restriction of module presheaves to `C/U`. The functor `Stacks.Sites.OverModules.FormulaExtension.extensionFunctor` takes a module presheaf `G` on the slice to the presheaf `j_{U!} G` with value `⊕_{φ : V ⟶ U} G(φ)` at `V`. On morphisms it acts by the given map on each summand (`extensionFunctor_map_lof`); `formulaι` is the inclusion of the summand at `φ`.

`extensionHomEquiv` identifies maps `j_{U!} G ⟶ H` with maps `G ⟶ j_U^* H`. The forward direction precomposes the restricted map with the inclusion of each summand. The inverse `extensionDesc` extends the family of maps supplied by the components of `G ⟶ j_U^* H` using the direct-sum universal property. These formulas are mutually inverse and natural in `H`, giving the adjunction `extensionAdjunction`.

For commutative `O` and a module presheaf `F` on `C`, `extensionTensorObjIso` gives `(j_{U!} G) ⊗ F ≅ j_{U!} (G ⊗ j_U^* F)`, where `G ⊗ j_U^* F` is `tensorPullback`. This is distributivity of tensor product over direct sums at each object. Both restriction compatibility and naturality in `G` are checked on pure tensors with the first factor in a single summand; `extensionTensorIso` packages the result as a natural isomorphism for fixed `F`, and `extensionTensorObjIso_hom_formulaι` states that it sends `formulaι φ a ⊗ₜ b` to `formulaι φ (a ⊗ₜ b)`.

These are constructions of presheaves, without sheafification. With morphisms of `C` in universe `v`, the section universe is `max v m`, accommodating the direct sum over arrows to `U`. The module docstring also announces naturality of the comparison in `F`; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceExtensionTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 15 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sites.OverModules.FormulaExtension.extensionTensorObjIso_naturality_right`, `Stacks.Sites.OverModules.FormulaExtension.tensorPullbackMap`, `Stacks.Sites.OverModules.FormulaExtension.tensorRightMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
