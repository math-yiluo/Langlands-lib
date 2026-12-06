# Comparing iterated and single base change

Module `StacksFrontier.AlgebraicGeometry.IteratedBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S, b : S₁ ⟶ S, c : S₂ ⟶ S₁ and d : T ⟶ S with an isomorphism e of S-schemes from c ≫ b to d, `Stacks.IteratedBaseChange.iso` identifies the iterated base change (X ×_S S₁) ×_{S₁} S₂ with X ×_S T. By `iso_hom_fst` it commutes with the projections to X, and by `iso_hom_snd` it carries the projection to T to the projection to S₂ followed by e.

For i : Y ⟶ X, `sourceMap i f b` is the induced morphism Y ×_S T ⟶ X ×_S T between the base changes of i ≫ f and of f along b. `sourceMap_fst` and `sourceMap_snd` give its projections, and the instance `isClosedImmersion_sourceMap` makes it a closed immersion when i is one.

`ker_ι_le_ker_of_range_le` shows that if the image of f : Y ⟶ X lies in an open V, then the kernel of the inclusion of V is contained in the kernel of f, as f factors through V.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IteratedBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
