# Compact weak generators on quasi-affine schemes

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QuasiAffineQuasiCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion j : U → X, derived restriction preserves quasi-coherent cohomology and defines `restrictedDerivedRestrict` on the corresponding full derived subcategories. If derived pushforward restricts to those subcategories, `isZero_of_isZero_quasiCoherentDerivedPushforward` shows that it detects zero objects: the counit identifies j^*Rj_*E with E. For a quasi-compact open immersion into a quasi-compact scheme, the file supplies the restricted adjunction j^* ⊣ Rj_* and the preservation by Rj_* of direct sums indexed by the universe of the schemes, at the locally small models.

For such j, the theorem `exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion` carries a single compact weak triangulated generator P of D_QCoh(𝒪_X) to the generator j^*P of D_QCoh(𝒪_U). Adjunction and preservation of coproducts transfer compactness. If an object on U is right orthogonal to all shifts of the restricted generator, its pushforward is right orthogonal to the original shifts, hence zero; detection then gives the result on U.

The theorem `exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine` applies this to the quasi-compact open immersion into the affine scheme of global sections. This is the quasi-affine special case of Tag 09IS, using a compact rather than a perfect generator. The general quasi-compact quasi-separated case and the applications announced in the module docstring are not proved here.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09IS](https://stacks.math.columbia.edu/tag/09IS) | `exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine` | FOR A QUASI-AFFINE SCHEME, and with the generator exhibited as a COMPACT rather than a perfect object. This weakens the affine hypothesis of Stacks.Duality.AffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine but does NOT reach the tag's quasi-compact quasi-separated statement. The route is the reverse of the source's: compact generation passes DOWN from a scheme to a quasi-compact open of it, by Stacks.Duality.OpenImmersion.isCompactlyGenerated_quasiCoherentDerivedCategory_of_isOpenImmersion, so from the affine case it reaches exactly the schemes with a quasi-compact open immersion into an affine scheme, the quasi-affine ones. The source's own induction over the quasi-compact opens, Tag 08DR, goes the other way and still needs Tag 09IQ at a quasi-compact quasi-separated scheme and the implication perfect implies compact of Tag 09M1, neither of which is in the library; see the implementation notes of StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffineQuasiCoherent.lean. Nothing here needs either: the generator is compact by construction and compactness is what the consumers of the tag ask for |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QuasiAffineQuasiCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 11 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Duality.LocallySmall.exists_isDerivedSheafHomRightAdjoint_of_fts_of_isQuasiAffine`, `Stacks.Duality.OpenImmersion.isCompactlyGenerated_quasiCoherentDerivedCategory_of_isOpenImmersion`, `Stacks.Duality.QuasiAffineGeneration.exists_isTriangulated_rightAdjoint_derivedQuasiCoherentι_of_isQuasiAffine`, `Stacks.Duality.QuasiAffineGeneration.exists_isTriangulated_rightAdjoint_qcqsRestrictedDerivedPushforward_of_isQuasiAffine`, `Stacks.Duality.QuasiAffineGeneration.isCompactlyGenerated_derivedQuasiCoherent_of_isQuasiAffine`, `Stacks.Duality.QuasiAffineGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory_of_isQuasiAffine`, `Stacks.Duality.QuasiAffineGeneration.isLeftAdjoint_derivedQuasiCoherentι_of_isQuasiAffine`, `Stacks.Duality.QuasiAffineGeneration.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_isQuasiAffine`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
