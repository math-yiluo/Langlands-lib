# Affine base change for direct images of quasi-coherent modules

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a cartesian square of schemes have horizontal arrows `g' : X' ⟶ X`, `g : S' ⟶ S` and vertical arrows `f' : X' ⟶ S'`, `f : X ⟶ S`. If `f` is affine and `F` is a quasi-coherent module on `X`, then the base-change map `g^* f_* F ⟶ f'_* (g')^* F` is an isomorphism. This is the base-change assertion of [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG), proved by `isIso_baseChangeNatTrans_of_isAffineHom`.

Cover `S'` by affine opens `V'` each lying over an affine open `V` of `S`. Restrict over both opens: `innerSquare` is the twice-restricted square, `innerIsPullback` shows it is still cartesian, and it has affine corners because `f` and its base change `f'` are affine. Inverse image preserves quasi-coherence, so the all-affine case `isIso_baseChangeNatTrans_of_affine` applies. Pasting with the restriction square of `f` over `V`, and identifying the horizontal arrows by `isIso_baseChangeNatTrans_congr`, gives invertibility for the square restricted over `V'` (`isIso_baseChangeNatTrans_comp_restrictSquare`), and the local criterion `isIso_baseChangeNatTrans_of_cover` on `S'` gives invertibility globally. `preimage_le_preimage` is the inclusion of opens these restrictions need.

The statement concerns underived direct image. It does not assert quasi-coherence of the direct image or give a comparison with derived direct image.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KG](https://stacks.math.columbia.edu/tag/02KG) | `isIso_baseChangeNatTrans_of_isAffineHom` | affine base change |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
