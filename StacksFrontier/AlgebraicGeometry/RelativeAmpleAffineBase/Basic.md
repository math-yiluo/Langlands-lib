# Relative ampleness over an affine base

Module `StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine scheme S and an invertible module L on X, `isRelativelyAmple_iff_isAmple` proves that L is ample relative to any morphism X ⟶ S exactly when L is ample on X.

`isAffineHom_preimage_ι` shows that the inclusion of the preimage of an affine open of S is affine. It is a base change of an affine morphism between the two affine schemes. Consequently, an ample L restricts to ample modules on all these preimages, and compactness of X from ampleness gives quasi-compactness over S.

In the other direction the test on the whole affine base gives ampleness on the top open of X. The lemma `isAmple_of_isAmple_modulePullback` descends ampleness from a pullback by a scheme isomorphism. It pulls back along the inverse and uses `modulePullbackInvIso`, constructed from the composition and identity isomorphisms for module pullback.

The equivalence uses the library's `Stacks.Ample.IsAmple` and requires affineness of S. Both directions use the pullback theorem for affine morphisms.

References include Tag 01VK, Tag 01VH, Tag 01PS, Tag 0B3E.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01VK](https://stacks.math.columbia.edu/tag/01VK) | `isRelativelyAmple_iff_isAmple` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.6.2 | `isAffineHom_preimage_ι` | (iii), special case |
| EGA | II 4.6.6 | `isRelativelyAmple_iff_isAmple` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeAmpleAffineBase/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
