# Stalkwise criteria for Cohen–Macaulay schemes

Module `StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The Cohen–Macaulay condition for schemes can be checked on local rings, at all points or at closed points only. The file also gives the Serre-condition test and the low-dimensional normal case.

The theorem `isCohenMacaulay_tfae_stalk` equates the scheme condition `IsCohenMacaulay X` with local Noetherianity together with Cohen–Macaulayness of the local rings at all points, or just at closed points.

The proof transports the local condition along the stalk isomorphisms: a private lemma shows that the section ring of a Noetherian affine open is Cohen–Macaulay exactly when all the stalks over that open are, the stalk being a localization of the section ring at a prime. In the closed-point test, every point specializes to a closed point, and Cohen–Macaulayness passes to the further localization at its generization.

The ring and local-ring predicates take explicit Noetherian witnesses in the equivalences. The proof relates the depth-equals-dimension and maximal Cohen–Macaulay forms of the local condition, and transports both along ring isomorphisms.

For a locally Noetherian scheme, `isCohenMacaulay_iff_forall_hasPropertySk` equates Cohen–Macaulayness with all of Serre's conditions `(Sₖ)`. On each stalk depth is at most dimension. The inequalities depth ≥ min(k, dimension) for every k then force equality, including when the dimension is infinite.

The theorem `isCohenMacaulay_of_isNormal_of_topologicalKrullDim_le_two` assumes local Noetherianity, normality and topological Krull dimension at most two. Each stalk has Krull dimension at most two. Normality supplies `(S₂)`, so its depth bound already gives the bound of every `(Sₖ)`.

The module docstring also announces tests on affine opens and open coverings and passage to open subschemes; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02IP](https://stacks.math.columbia.edu/tag/02IP) | `isCohenMacaulay_tfae_stalk` |  |
| [0342](https://stacks.math.columbia.edu/tag/0342) | `isCohenMacaulay_iff_forall_hasPropertySk` |  |
| [0B3D](https://stacks.math.columbia.edu/tag/0B3D) | `isCohenMacaulay_of_isNormal_of_topologicalKrullDim_le_two` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.7.1 | `isCohenMacaulay_tfae_stalk` |  |
| EGA | IV 7.3.9 | `localCohenMacaulay_iff_depth_eq` | (i), special case |
| EGA | IV 5.8.6 | `isCohenMacaulay_of_isNormal_of_topologicalKrullDim_le_two` | (ii), dim ≤ 2 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/CohenMacaulayCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 15 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsCohenMacaulay.restrict`, `AlgebraicGeometry.affine_cover_iff_locallyCohenMacaulay`, `AlgebraicGeometry.all_affine_opens_iff_locallyCohenMacaulay`, `AlgebraicGeometry.isCohenMacaulay_iff_locallyCohenMacaulay`, `AlgebraicGeometry.isCohenMacaulay_tfae_cover`, `AlgebraicGeometry.locallyCohenMacaulay`, `AlgebraicGeometry.openStalkIsLocalRing`, `AlgebraicGeometry.open_cover_iff_locallyCohenMacaulay`, `AlgebraicGeometry.open_stalk_locallyCohenMacaulay_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
