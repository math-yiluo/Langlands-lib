# Quasi-coherence of direct image under a quasi-compact quasi-separated morphism

Module `StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For quasi-compact quasi-separated f : X → S and quasi-coherent F, `pushforward_isQuasicoherent` proves that f_*F is quasi-coherent (Tag 01LC).

Over an affine base (`isQuasicoherent_pushforward_of_isAffine`), the property "f_* of `pushRestrict F W` is quasi-coherent" is proved for W = ⊤ by the induction principle on opens of a quasi-compact quasi-separated scheme (`CompactOpenInduction.top_of_qcqs_over_affine`). For W affine, W → X → S is a morphism of affine schemes. The union step `isQuasicoherent_pushforward_sup`: when the property holds for U, V and U ∩ V, `mayerVietorisIso` presents the object on U ∪ V as a kernel, which f_* preserves, and quasi-coherence is closed under biproducts (`isQuasicoherent_biprod`) and kernels (`isQuasicoherent_kernel'`). Finally `topPushRestrictIso` identifies F with `pushRestrict F ⊤`, the adjunction unit at ⊤ being invertible (`isIso_unit_top`).

The general case uses the affine opens of S: the pushforward restricts there to the pushforward of the source restriction, and quasi-compactness, quasi-separatedness and quasi-coherence persist in this localization.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01LC](https://stacks.math.columbia.edu/tag/01LC) | `pushforward_isQuasicoherent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeMayerVietoris/Qcoh.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
