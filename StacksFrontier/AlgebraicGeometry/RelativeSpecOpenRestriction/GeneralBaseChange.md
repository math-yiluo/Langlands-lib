# Pullback preserves quasi-coherence of algebra sheaves

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecOpenRestriction.GeneralBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any morphism g from T to S, the source T has a cover by affine opens W each mapping into some affine open V of S (`exists_affineOpen_factorization`, `isOpenCover_affineFactorization`, indexed by `AffineFactorization g`). `algebraPullbackRestrictIso` compares restriction to W after pulling back along g with first restricting to V and then pulling back along the induced morphism W → V. The equality of the composite morphisms gives this comparison by functoriality of algebra pullback.

A quasi-coherent algebra restricts to a quasi-coherent algebra on V, and its pullback to W is quasi-coherent by the affine result, so the restriction to W of the pullback along g is quasi-coherent (`isQuasicoherent_algebraPullback_restrict`). Locality of quasi-coherence on the cover then yields the instance `isQuasicoherent_algebraPullback_obj`: the base change of a quasi-coherent algebra along g is quasi-coherent, with no affineness or flatness assumption on g.

The file also has `isIso_baseChangeAlgebraHom`, an alias of `Stacks.AlgebraPullbackQcoh.isIso_baseChangeAlgebraHom`: for X affine over S, the comparison from the base change along g of the direct image of 𝒪_X to the direct image of the structure sheaf of X ×_S T is an isomorphism (the base-change assertion of Tag 01SA). The module docstring also announces a packaged form of the quasi-coherence statement; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecOpenRestriction/GeneralBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.affineAlgebraAntiEquivalence`, `Stacks.AffineAlgebraEquivalence.isQuasicoherentAlgebraPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
