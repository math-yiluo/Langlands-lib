# Compact generation and the right adjoint to derived pushforward

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QcqsCompactGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact quasi-separated scheme, `exists_finite_compact_generators` gives a finite family of compact objects in the derived category with quasi-coherent cohomology. Being right orthogonal to all shifts of the family forces an object to be zero. Hence `isCompactlyGenerated_quasiCoherentDerivedCategory`: D_QCoh(𝒪_X) is compactly generated in the sense of [Stacks, Tag 09SQ]. The proof works in the locally small derived-category model with coproducts indexed in the universe of the scheme.

The induction adds one affine open to an already covered quasi-compact open. Their overlap in the affine is a finite union of principal opens. The Koszul complex of the defining functions is compact and restricts to zero on the overlap, and it detects the part invisible on the overlap. For each compact generator P on the old open U, `exists_isCompactObject_restrict_iso_biprod_shift` lifts the restriction of P ⊕ P[1] to the overlap to a compact object on the affine, and the two are glued; an extra generator is glued from zero on U and the affine Koszul complex (`koszulQC`). The glued objects are compact because compactness can be checked on U and on the affine. Orthogonality to the extra generator identifies an object with derived pushforward of its restriction to the old open, and orthogonality to the lifted family forces that restriction to vanish.

For a morphism between such schemes, derived pushforward preserves quasi-coherent cohomology and commutes with coproducts. Brown representability then gives Rf_* : D_QCoh(𝒪_X) → D_QCoh(𝒪_Y) a right adjoint, as stated by `isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs`; the instance `isLeftAdjoint_quasiCoherentDerivedPushforward_of_qcqs` gives the same for the restriction of Rf_* defined by any proof that it preserves quasi-coherent cohomology. The generators are shown to be compact, not perfect, and they form a finite family rather than a single object. The module docstring also announces a version with an exact right adjoint; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A9E](https://stacks.math.columbia.edu/tag/0A9E) | `isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QcqsCompactGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 31 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.exists_isTriangulated_rightAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs`, `Stacks.Duality.QcqsGeneration.isCompactlyGenerated_of_affineCover`, `Stacks.Duality.QcqsGeneration.isCompactlyGenerated_of_cover`, `Stacks.Duality.QcqsGeneration.isCompactlyGenerated_of_step`, `Stacks.Duality.QcqsGeneration.isCompactlyGenerated_of_step'`, `Stacks.Duality.QcqsGeneration.isZero_of_isZero_derivedRestrict`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
