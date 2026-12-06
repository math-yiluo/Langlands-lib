# The inverse-image stalk comparison on germs

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.MateStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf `F` on `Y` and a continuous map `f : X ⟶ Y`, `germ_stalkSheafPullbackMateNatIso` computes the stalk comparison `F_{f(x)} ≅ (f⁻¹F)_x` supplied by the inverse-image/skyscraper adjunctions: it sends the germ of a section over an open `V ∋ f(x)` to the germ at `x` of its image under the inverse-image/direct-image adjunction unit over `f⁻¹V`. The stalk/skyscraper unit on an open containing its point is the germ map, so evaluating an adjoint transpose there yields the formula.

For a scheme morphism `g : T ⟶ S`, `germ_comp_inverseImageStructureMap` identifies the section map of the transpose of `g⁻¹𝒪_S ⟶ 𝒪_T` with the structure-sheaf comorphism. Consequently `stalkInverseImageMate_inverseImageStructureMap` identifies the stalk of that map, after the inverse-image comparison, with `g.stalkMap t : 𝒪_{S,g(t)} ⟶ 𝒪_{T,t}`; the proof checks equality on germs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/MateStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
