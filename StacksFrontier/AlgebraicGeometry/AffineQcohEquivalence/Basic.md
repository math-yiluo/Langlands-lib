# An adjunction over the pushed-forward structure sheaf

Module `StacksFrontier.AlgebraicGeometry.AffineQcohEquivalence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S, `pullbackModules` is the left adjoint of direct image from 𝒪_X-modules to f_*𝒪_X-modules (`pullbackPushforwardAdjunction`). It is defined as Mathlib's pullback of sheaves of modules along the identity of f_*𝒪_X (`idPushforwardRing`); mathematically it is 𝒢 ↦ f^*𝒢 ⊗_{f^*f_*𝒪_X} 𝒪_X, but no such formula is proved. It preserves colimits and carries the free module on a type to the free module on the same type, using that the inverse image of opens is a final functor (`final_opensMap`). `isQuasicoherent_pullbackModules_of_presentation` uses a global free presentation and preservation of its cokernel to obtain quasi-coherence of the image.

For f affine, `affineQuasicoherentPushforward` is direct image restricted to quasi-coherent modules. `isEquivalence_affineQuasicoherentPushforward` proves that it is an equivalence, the first assertion of Tag 01SB, given three hypotheses: the left adjoint preserves quasi-coherence, and the unit and counit are invertible on the respective quasi-coherent subcategories. Restricting those transformations yields the unit and counit of the equivalence. This declaration is a reduction, not a proof of the three hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohEquivalence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.AffineQcohEquivalence.pushforward_idPushforwardRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
