# Global sections of the Rees sheaf and the induced scalar map

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.ReesSpecStructureSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B be the Rees algebra of an ideal I of a commutative ring A, X a scheme over Spec A with structure map f, ℐ = I·𝒪_X (`baseIdealSheaf`), and X' the relative spectrum over X of the Rees algebra sheaf ⨁ₙ ℐⁿ. The file builds a closed immersion X' ⟶ Spec(B) ×_{Spec A} X whose ring map on global sections is computed.

## Main definitions and results

- `reesPullbackAlgebra` is the algebra pullback f^* B̃ of the Rees algebra sheaf of Spec A. `reesPullbackAlgebraIso` identifies it with the direct image of the structure sheaf of Spec(B) ×_{Spec A} X along the second projection (the base-change comparison of Tag 01SA, composed with the identification of B̃ with the direct image of the structure sheaf of Spec B), and `reesPullbackRelativeSpecIso` is the induced isomorphism over X between the fibre product and the relative spectrum of f^* B̃.
- `reesClosedImmersion` (the underlying morphism of `reesClosedImmersionOver`) is the morphism of relative spectra induced by the comparison ψ = `baseReesComapPullbackHom` from f^* B̃ to ⨁ₙ ℐⁿ, followed by the inverse of that isomorphism. `isClosedImmersion_reesClosedImmersion` shows it is a closed immersion, since ψ is locally surjective.
- `pushforwardAlgebraMap_reesClosedImmersionOver`: its algebra map is ψ between the two identifications; `appTop_reesClosedImmersion_eq` reads this on global sections.
- `appTop_pullbackFst`: the ring map of the projection to Spec B on global sections is the unit of the algebra-pullback adjunction followed by the base-change comparison.
- `appTop_reesSpecStructure`: the ring map of the composite X' ⟶ Spec B on global sections is the composite, at the open ⊤, of the inverse of `specReesAlgebraSheafIso`, the adjunction unit, ψ, and the identification of ⨁ₙ ℐⁿ with the direct image of the structure sheaf of X'.

The isomorphisms are built from relative-spectrum constructions whose algebra maps are known (Tag 01S8), so the results follow by rewriting with those algebra maps and the naturality of the adjunction unit. The instances `isAffineHom_reesSpecToBase` and `isAffineHom_pullbackSnd_reesSpecToBase` record that Spec B ⟶ Spec A and its base change are affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSpecStructureSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
