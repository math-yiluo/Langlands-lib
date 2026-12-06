# Associator and unitors of the tensor product sheaf on local pure tensors

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAssociatorSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of rings is a sheaf, and give sheaves of `O`-modules the library's monoidal structure whose tensor product is the sheafification of the objectwise tensor product. A local pure tensor is the image under the sheafification unit of `x ⊗ₜ y`. The file computes the associator and the unitors on local pure tensors.

## Main results

- `tensorSheafAssociator_hom_val_app_tmul`, `associator_hom_val_app_tmul`, `associator_inv_val_app_tmul`: the associator sends the local pure tensor of `(m ⊗ n)` with `p` to that of `m` with `(n ⊗ p)`, and back.
- `tensorSheafLeftUnitor_hom_val_app_tmul`, `leftUnitor_hom_val_app_tmul`, `rightUnitor_hom_val_app_tmul`: the unitors send `r ⊗ m` and `m ⊗ r` to `r • m`.

Helpers compute the comparison isomorphisms and the sheafified presheaf associator on pure tensors (`tensorSheafAssocLeft_hom_val_app_tmul`, `tensorSheafAssocRight_hom_val_app_tmul`, `sheafify_map_associator_val_app_tmul`), and evaluate composites and cancel isomorphisms on sections (`comp_val_app_apply`, `inv_val_app_hom_val_app`). All are in the namespace `Stacks.SheafOfModules`.

## Proofs

The associator formula composes the formulas for the two comparison isomorphisms and the sheafified presheaf associator.

## Watch for

- The monoidal structure is the library's own (`Strict.monoidalCategory`), not one from Mathlib.
- Modules and rings share one universe `w`. The module docstring also announces a local direct-summand theorem, which is not proved here.
- The formulas for the tensor product sheaf and the monoidal structure assume `HasWeakSheafify` and `WEqualsLocallyBijective` for abelian groups on `J`.

## References

Tag 01CA and Tag 05NA.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAssociatorSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_cover_localDualBasis_tensorSheaf`, `Stacks.SheafOfModules.exists_cover_retract_finiteFree_of_exactPairing_tensorSheaf`, `Stacks.SheafOfModules.hom_val_app_inv_val_app`, `Stacks.SheafOfModules.tensorSheafMap_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
