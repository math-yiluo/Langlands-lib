# Inverse images of finite intersections and affine restrictions

Module `StacksFrontier.AlgebraicGeometry.UniformVanishingDirectImage.AffineBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Scheme.Hom.finsetInf_preimage` shows that inverse image under a scheme morphism commutes with intersections indexed by a nonempty finite set, by induction using the binary intersection formula.

For f : X ⟶ S, let A ⊆ X, S₀ ⊆ S and V ⊆ S₀ be affine opens with A ⊆ f⁻¹(S₀). `isAffineOpen_inf_preimage_of_le` proves that A ∩ f⁻¹(V) is affine. The restriction A ⟶ S₀ of f is a morphism of affine schemes, hence affine, so the inverse image in A of the affine open V is affine, and its image under the open immersion of A is A ∩ f⁻¹(V). No affineness of f itself is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/UniformVanishingDirectImage/AffineBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
