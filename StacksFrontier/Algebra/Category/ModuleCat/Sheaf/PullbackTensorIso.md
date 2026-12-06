# Pullback and tensor products via filtered colimits

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : C ⥤ D` be a representably flat functor between small categories in universe `u`, and let `α : S ⟶ F.op ⋙ R` be a map of presheaves of commutative rings. With ring and module sections in universe `w` and `UnivLE.{u,w}`, `Stacks.PullbackTensor.pullbackTensorIso` is the natural isomorphism
`α^*(M ⊗_S N) ≅ α^*M ⊗_R α^*N` for the objectwise tensor product of module presheaves.

## Main results

- `extendScalarsTensorIso` gives `B ⊗_A (M ⊗_A N) ≅ (B ⊗_A M) ⊗_B (B ⊗_A N)` for a map of commutative rings `A → B`. The presheaf versions are `extendScalarsTensorObjIso` on a pair of modules and `extendScalarsTensorIsoBifunctor` natural in both.
- For the colimit in the pullback model, `diagramTensorIso` identifies the diagram for the tensor product with the tensor of the two diagrams. The lemma `isColimit_tensorCocone` shows that tensoring the two colimit cocones gives a colimit cocone. The resulting `colimitTensorIso` sends the germ of `r ⊗ (a ⊗ b)` to the tensor of the germs of `r ⊗ a` and `1 ⊗ b` by `colimitTensorIso_hom_germTmul`. The isomorphism is natural in the object of the target category and the module arguments, as assembled in `objTensorIso` and `colimitPullbackTensorIso`.
- For a morphism of ringed spaces `f : X ⟶ Y` in universes `RingedSpace.{u,u}` and module sheaves in universe `u`, `pullbackTensorSheafObjIso` gives an objectwise isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B`.

## Proof

The presheaf result composes the extension-of-scalars and colimit isomorphisms in the pullback model. The diagonal of the filtered indexing category is final, and tensoring preserves colimits in each variable, giving the colimit comparison. The sheaf result uses `sheafificationTensorObjIso` (Tag 0GMW) and the comparisons between the sheaf pullback and sheafification of the presheaf pullback.

## Watch for

The ringed-space isomorphism is only stated on each pair of module sheaves here; equality of its forward map with the canonical comparison from Tag 01CD is a separate result. The module docstring also lists the objectwise isomorphism for the concrete pullback model and formulas for the extension-of-scalars isomorphisms on pure tensors; they are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 13.4 | `pullbackTensorSheafObjIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 33 declarations of the source file 27 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensor.extendScalarsTensorIso_hom_tmul`, `Stacks.PullbackTensor.extendScalarsTensorIso_inv_tmul`, `Stacks.PullbackTensor.extendScalarsTensorObjIso_hom_tmul`, `Stacks.PullbackTensor.extendScalarsTensorObjIso_inv_tmul`, `Stacks.PullbackTensor.modelPullbackTensorObjIso`, `Stacks.PullbackTensor.toRingCatMap_id`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
