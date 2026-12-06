# Stalkwise criteria for regular schemes

Module `StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isRegular_tfae` gives the equivalence of regularity, local Noetherianity with regular stalk rings at all points, and local Noetherianity with regular stalk rings at closed points. For the passage from closed points to all points, specialize a given point to a closed point and work on an affine neighbourhood of the latter. Regularity passes from the localization at the prime of the closed point to the localization at the smaller prime of its generalization (`regular_atPrime_of_le`, for a Noetherian ring and nested primes p ≤ q).

`StacksIsRegular.restrict` proves regularity of open subschemes, since their stalk rings agree with those of the ambient scheme and local Noetherianity restricts. Regularity itself implies local Noetherianity (`isLocallyNoetherian_of_isRegular`).

The module docstring also announces characterizations by affine opens and open coverings and by Serre's conditions (R_k); these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02IT](https://stacks.math.columbia.edu/tag/02IT) | `isRegular_tfae` |  |
| [02IU](https://stacks.math.columbia.edu/tag/02IU) | `StacksIsRegular.restrict` | open subschemes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/RegularCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_affine_cover_isRegularRing_iff`, `AlgebraicGeometry.exists_open_cover_isRegular_iff`, `AlgebraicGeometry.forall_affineOpen_isRegularRing_iff`, `AlgebraicGeometry.isRegular_iff_forall_isRegularInCodimension`, `AlgebraicGeometry.isRegular_of_forall_affineOpen`, `AlgebraicGeometry.isRegular_tfae_cover`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsRegular.restrict` is `AlgebraicGeometry.StacksIsRegular.restrict` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
