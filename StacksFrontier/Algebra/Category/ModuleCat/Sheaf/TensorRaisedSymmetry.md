# Symmetry of the tensor product of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorRaisedSymmetry`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The library's tensor product of sheaves of modules, `Stacks.SheafOfModules.Tensor.sheafTensor R` for a sheaf of commutative rings `R` on a site, allows a module universe different from the ring universe. Mathlib's braiding on presheaves of modules requires the module universe to contain the ring universe, so this file builds the symmetry `F ⊗ G ≅ G ⊗ F` by hand and deduces colimit preservation in the first variable.

## Main definitions and results

- `Stacks.SheafOfModules.TensorRaised.presheafTensorSwap`, `presheafTensorSwapIso`: for presheaves of modules `F`, `G` in one universe `z`, the isomorphism of objectwise tensor products given on sections by `x ⊗ y ↦ y ⊗ x`; `presheafTensorSwap_tmul` gives its value on pure tensors and `presheafTensorSwap_naturality` its naturality in both variables.
- `tensorSwapRaisedIso R F G`: the symmetry `F ⊗ G ≅ G ⊗ F` of sheaves of modules, the sheafification of the presheaf symmetry; `tensorSwapRaised_naturality`: its naturality in both variables.
- `tensorRightRaisedIso`: the functors `- ⊗ F` and `F ⊗ -` are isomorphic.
- `tensorRightRaised_preservesColimits` (also an instance): `- ⊗ F` preserves colimits of size `(colimitMorphismUniverse, z)`; it is transported along `tensorRightRaisedIso` from the statement for `F ⊗ -`, `TensorColimits.tensorLeft_preservesColimits`.

## Watch for

- The symmetry is stated only for two factors in the same module universe.
- Hypotheses: `J.HasSheafCompose (forget₂ CommRingCat RingCat)` (dropped from some statements), and `HasWeakSheafify J AddCommGrpCat` with `J.WEqualsLocallyBijective AddCommGrpCat` in the module universe (`z`).
- The module docstring lists a definition `tensorRightRaised`; the file contains no declaration of that name, only `tensorRightRaisedIso`. It also announces a right unitor for the lifted structure sheaf, which is not constructed here.

## References

Tag 0GMW, for the tensor product with independent universes, and Tag 05NB; the file calls `tensorRightRaised_preservesColimits` Tag 05NB in the first variable.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorRaisedSymmetry.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorRaised.rightUnitorRaisedIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
