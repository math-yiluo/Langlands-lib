# The algebra pullback comparison on sections and germs

Module `StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : T ⟶ S` be a morphism of schemes and `A` a sheaf of commutative `𝒪_S`-algebras. The module comparison takes the module pullback `g^*` of the underlying module of `A` to the underlying module of the algebra pullback `g⁻¹A ⊗_{g⁻¹𝒪_S} 𝒪_T`. For a section `a` over an open `V ⊆ S`, `comparison_app_moduleUnit_algebraPullbackMap` computes the image of its module-adjunction unit section over `g⁻¹V`: it is the image under the algebra pullback map of the ring-sheaf adjunction unit section of `a`. `germ_comparison_moduleUnit` gives the corresponding equality of germs at any `t ∈ g⁻¹V`.

The module adjunction identity evaluates the comparison on the module unit as its adjoint transpose. The maps used to restrict scalars and compare pushforwards leave the underlying sections unchanged, so this transpose is evaluated by the ring-sheaf adjunction unit followed by the algebra pullback map. These formulas do not require quasi-coherence and do not assert invertibility.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
