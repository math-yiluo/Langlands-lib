# The quasi-coherent equivalence for an affine morphism

Module `StacksFrontier.AlgebraicGeometry.AffineQcohUnit.Equivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism f : X → S, `isEquivalence_affineQuasicoherentPushforward` shows that direct image induces an equivalence from quasi-coherent 𝒪_X-modules to quasi-coherent modules over f_*𝒪_X, the first assertion of Tag 01SB. The quasi-inverse is the left adjoint of direct image over f_*𝒪_X, restricted to quasi-coherent modules; the formula 𝒢 ↦ f^*𝒢 ⊗_{f^*f_*𝒪_X} 𝒪_X of the docstring is not proved for it. The proof feeds three results of other files into the reduction of Tag 01SB: this left adjoint preserves quasi-coherence, and the unit and counit of the adjunction are invertible at quasi-coherent modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01SB](https://stacks.math.columbia.edu/tag/01SB) | `isEquivalence_affineQuasicoherentPushforward` | the equivalence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohUnit/Equivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
