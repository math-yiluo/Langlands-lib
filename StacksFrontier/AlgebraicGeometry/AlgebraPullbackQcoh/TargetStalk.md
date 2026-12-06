# Stalk of algebra pullback as a scalar extension

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.TargetStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `g : T ⟶ S`, a sheaf `A` of commutative `𝒪_S`-algebras, and `t ∈ T`, `targetStalkIso` identifies the stalk at `t` of the algebra pullback with the commutative-ring tensor product `𝒪_{T,t} ⊗_{𝒪_{S,g(t)}} A_{g(t)}`.
The `𝒪_{S,g(t)}`-algebra structure on `𝒪_{T,t}` is the one built from the underlying ringed spaces, whose ring map is the scheme stalk map (`ofHom_commStalkRingMap`). `targetStalkLinearEquiv` gives the corresponding linear equivalence over `𝒪_{T,t}`.

The stalk of the pushout that defines algebra pullback is transported by the inverse-image stalk isomorphisms on the two inverse-image corners (`isPushout_stalk_target`). Naturality identifies the top arrow with the stalk of the algebra structure map, and compatibility with the scheme comorphism identifies the left arrow with the scheme stalk map. The transported pushout is the displayed tensor product. Comparison of the pushout legs fixes the `𝒪_{T,t}`-structure and sends `1 ⊗ germ a` to the germ of the image of `a` under the ring-sheaf adjunction unit and then the algebra pullback map (`targetStalkIso_hom_one_tmul_germ`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/TargetStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
