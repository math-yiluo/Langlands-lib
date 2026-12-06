# Unit isomorphisms for tensor products of sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings on a site whose underlying presheaf of rings is a sheaf (hypothesis `h𝒪`), and assume weak sheafification of abelian groups with locally bijective weak equivalences. For a sheaf of O-modules A, `Stacks.SheafOfModules.tensorSheafUnitRightIso` and `tensorSheafUnitLeftIso` identify A ⊗ O and O ⊗ A with A, for the tensor product `Stacks.SheafOfModules.Tensor.sheafTensor`. The construction sheafifies the sectionwise module unitor and uses the comparison between sheafifying the underlying presheaf of A and A itself. The lemmas `sheafify_map_toSheafify_apply`, `sheafifyValIso_hom_toSheafify_apply` and `sheafifyValIso_inv_app` compute those comparisons on sections by naturality and the triangle identities.

After applying the sheafification unit, x ⊗ r and r ⊗ x both map to r • x by the corresponding unitor (`tensorSheafUnitRightIso_hom_toSheafify_tmul`, `tensorSheafUnitLeftIso_hom_toSheafify_tmul`). The inverse formulas `tensorSheafUnitRightIso_inv_app` and `tensorSheafUnitLeftIso_inv_app` send x to the image of x ⊗ 1 or 1 ⊗ x.

For a ringed space X whose carrier and rings lie in one universe, `Stacks.RingedSpace.tensorSheafUnitRightIso` and `Stacks.RingedSpace.tensorSheafUnitLeftIso` are the same isomorphisms on the site of opens, with the two forward formulas `tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul` and `tensorSheafUnitLeftIso_hom_tensorSheafUnit_tmul`. `AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso` and `tensorSheafUnitLeftIso` restate them once more, and `AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso_hom_toTensorSheafSection` gives the left formula with the section map `toTensorSheafSection`. The module docstring also lists the right-hand formula in that spelling, the inverse formulas on a ringed space and a comparison of the two section maps; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorUnitSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 18 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso_inv_app`, `AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso_hom_toTensorSheafSection`, `AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso_inv_app`, `AlgebraicGeometry.SheafOfModules.toTensorSheafSection_eq_tensorSheafUnit`, `Stacks.RingedSpace.tensorSheafUnitLeftIso_inv_app_tensorSheafUnit`, `Stacks.RingedSpace.tensorSheafUnitRightIso_inv_app_tensorSheafUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
