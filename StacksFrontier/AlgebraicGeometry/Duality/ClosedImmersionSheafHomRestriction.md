# Restriction of derived sheaf Hom and dualizing complexes

Module `StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionSheafHomRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.Duality.ClosedImmersionRestriction`, let i : Z ↪ W be a closed immersion and U = i⁻¹(V) for an open V of W. `derivedSheafHomRestrictIso` identifies Rℰom(𝒪_Z,K)|_U with Rℰom(𝒪_U,K|_V), naturally in K ∈ D(𝒪_W). The notation denotes sheaf Hom with exact support, valued on the closed subscheme. The isomorphism is the conjugate under adjunction of `derivedPushforwardJShriekIso`: closed-immersion pushforward commutes with extension by zero. The underived comparison is invertible by the unit for extension by zero and the counit for a module with zero stalks outside V. `derivedSheafHomTransportIso` additionally compares along isomorphisms of the two closed immersions.

If W is locally Noetherian and K is dualizing, `isDualizingComplex_derivedSheafHom` shows that Rℰom(𝒪_Z,K) is dualizing on Z. Over an affine V where K is modeled by a dualizing complex ω over A = Γ(W,V), `hasDualizingModelOn_derivedSheafHom` obtains the model RHom_A(B,ω) for B = Γ(Z,U), dualizing by finiteness of the quotient A → B. The preimages of affine opens cover Z. `isDualizingComplex_locallySmall_derivedSheafHom` transports the result to the locally small derived categories.

`isDualizingComplex_rightAdjoint_of_isClosedImmersion` gives the same conclusion for a supplied right adjoint to Ri_* on D_QCoh, when K is bounded below: the counit comparison identifies its value with derived sheaf Hom. For i : X ↪ P and p : P → Y quasi-compact and quasi-separated with quasi-compact P and Y and locally Noetherian P, `isDualizingComplex_twistedInverseImage_comp_of_isClosedImmersion` shows that (i ≫ p)^×K is dualizing when p^×K is bounded below and dualizing, using (i ≫ p)^× ≅ i^× ⋙ p^×.

The restriction, transport and affine statements are at the standard model `CategoryTheory.HasDerivedCategory.standard`; the twisted inverse images are at the locally small model.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.3.1 | `jShriek_preservesFiniteColimits` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionSheafHomRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
