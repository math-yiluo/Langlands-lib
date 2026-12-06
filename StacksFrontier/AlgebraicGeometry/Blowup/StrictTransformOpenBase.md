# Restriction of strict transforms to an open of the base

Module `StacksFrontier.AlgebraicGeometry.Blowup.StrictTransformOpenBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S, let K be ideal sheaf data on S, let V ⊆ S be open and let F be a sheaf of modules on X. `exists_strictTransformBlowUp_iso_restrict` gives an isomorphism eT from the blowup of V in `K.comap V.ι` to the inverse image of V in the blowup of S in K, and an isomorphism eY from the strict transform of X ×_S V to the restriction of the strict transform of X over that open, compatible with the strict-transform morphisms to the two blowups. It also gives an isomorphism between the strict-transform module of the restriction of F and the pullback along eY of the restriction of the strict-transform module of F. The statement only asserts that these isomorphisms exist.

The proof takes the cartesian square of the blowups over V ⟶ S (tag 0805), whose top arrow is an open immersion with image the inverse image of V, and the induced open immersion j of the ambient fibre products. The exceptional ideal of the blowup of V is the inverse image of that of the blowup of S, so the exceptional preimages correspond under j, and `Stacks.StrictTransform.schemeRestrictIso` and `moduleRestrictIso` compare the strict transforms of X and of F along j; pasting cartesian squares identifies the result with the restriction over the open of the blowup. `surjective_base_of_isIso` records that the underlying map of an isomorphism of schemes is surjective.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformOpenBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
