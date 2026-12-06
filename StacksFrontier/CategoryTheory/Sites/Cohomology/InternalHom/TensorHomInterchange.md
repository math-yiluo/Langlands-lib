# Naturality of the tensor–internal-Hom interchange

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`tensorHomInterchange` is the chain map `Tot(K ⊗ SheafHom(M, L)) ⟶ SheafHom(M, Tot(K ⊗ L))` of Tag 0BYT. It is defined as the diagonal morphism `K ⟶ SheafHom(L, Tot(K ⊗ L))` tensored with the identity of `SheafHom(M, L)`, followed by the composition morphism. `tensorHomInterchange_applyHomSectionOver` computes its evaluation on a homogeneous section of `M` over a further slice object as the tensor of the restricted `K`-section with the evaluated Hom section, with the total degrees added; `tensorHomInterchange_applyHomSection` gives the same-open formula. Both follow by substituting the corresponding formulas for the diagonal and composition morphisms.

`tensorHomInterchange_natural` is covariant in `K`, `L` and contravariant in `M`. The proof tests the square on homogeneous tensors and evaluations (`tensorTotalHomSection_ext`), using compatibility of tensor and Hom maps with those formulas. The tensor-variable and Hom source specializations are `tensorHomInterchange_natural_tensor` and `tensorHomInterchange_natural_source`. The interchange is a morphism of ordinary complexes, not an asserted isomorphism. The module docstring also announces a structure packaging the morphism with its characterisation, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYT](https://stacks.math.columbia.edu/tag/0BYT) | `tensorHomInterchange_natural` | functoriality in all three complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 7 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.TensorHomInterchangeConstruction`, `AlgebraicGeometry.RingedSite.TensorHomInterchangeConstruction.ctorIdx`, `AlgebraicGeometry.RingedSite.TensorHomInterchangeConstruction.interchange`, `AlgebraicGeometry.RingedSite.TensorHomInterchangeConstruction.interchange_tmul`, `AlgebraicGeometry.RingedSite.TensorHomInterchangeConstruction.mk`, `AlgebraicGeometry.RingedSite.tensorHomInterchangeConstruction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
