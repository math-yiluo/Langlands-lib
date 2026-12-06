# The canonical pullback–tensor isomorphism

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorCanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → Y of ringed spaces and 𝒪_Y-module sheaves A and B, `Stacks.PullbackTensor.pullbackTensorSheafObjIso_hom_eq_comparison` identifies the constructed isomorphism `pullbackTensorSheafObjIso f A B` : f*(A ⊗ B) ≅ f*A ⊗ f*B with the canonical comparison `Stacks.RingedSpace.comparison f A B`, in the sense that its forward map is that comparison. The instance `isIso_comparison` therefore supplies invertibility for every A and B, without a flatness hypothesis. Spaces, rings and modules are in a common universe. The module docstring also lists a lemma computing the components of `Stacks.RingedSpace.comparisonIso`, which is not in the file.

The operations `shUnit` and `preUnit` send local sections into their sheafification and presheaf pullback, respectively. The latter is represented by the germ of 1 ⊗ m at the identity-arrow index `unitArrow` of the pullback colimit. `pullbackTensorIso_hom_preUnit_tmul` uses this description to send the unit image of a presheaf pure tensor to the pure tensor of the two unit images. At the sheaf level, the comparisons of left adjoints transport these units, and the sheafification tensor comparison has the analogous pure-tensor formula. The four maps of the constructed isomorphism thus give the pure-tensor formula that characterizes the canonical comparison under the adjunction.

References: [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) and [Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensorCanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.PullbackTensor.comparisonIso_hom_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
