# Quasi-affine morphisms of schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StacksIsQuasiAffineHom` requires that the inverse image of every affine open of the target be quasi-affine. `isSeparated_of_isQuasiAffineHom` proves separatedness by testing on an affine cover of the target and using separatedness of each quasi-affine inverse image over the terminal scheme. `quasiCompact_of_isQuasiAffineHom` follows by quasi-compactness of each such inverse image. Conversely, for a quasi-affine source and quasi-separated target, `isQuasiAffineHom_of_isQuasiAffine_of_quasiSeparatedSpace` makes every morphism quasi-affine: the inverse images of affine opens are quasi-compact and immerse into a quasi-affine scheme, so they are quasi-affine. The three results are instances.

The module docstring also announces a characterization of quasi-affine morphisms with affine source by quasi-compactness; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01SK](https://stacks.math.columbia.edu/tag/01SK) | `StacksIsQuasiAffineHom` |  |
| [01SL](https://stacks.math.columbia.edu/tag/01SL) | `isSeparated_of_isQuasiAffineHom` | separated |
| [01SL](https://stacks.math.columbia.edu/tag/01SL) | `quasiCompact_of_isQuasiAffineHom` | quasi-compact |
| [01SP](https://stacks.math.columbia.edu/tag/01SP) | `isQuasiAffineHom_of_isQuasiAffine_of_quasiSeparatedSpace` | quasi-separated target |
| [054G](https://stacks.math.columbia.edu/tag/054G) | `isQuasiAffineHom_of_isQuasiAffine_of_quasiSeparatedSpace` | absolute corollary |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.2.4 | `isSeparated_of_isQuasiAffineHom` | more general |
| EGA | II 5.1.6 | `isSeparated_of_isQuasiAffineHom` | partial |
| EGA | II 5.1.8 | `isQuasiAffineHom_of_isQuasiAffine_of_quasiSeparatedSpace` | X q-affine ⇒ f q-affine |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Affine/QuasiAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isQuasiAffineHom_iff_quasiCompact`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsQuasiAffineHom` is `AlgebraicGeometry.StacksIsQuasiAffineHom` here; `AlgebraicGeometry.IsQuasiAffineHom.isQuasiAffine_preimage` is `AlgebraicGeometry.StacksIsQuasiAffineHom.isQuasiAffine_preimage` here; `AlgebraicGeometry.IsQuasiAffineHom.mk` is `AlgebraicGeometry.StacksIsQuasiAffineHom.mk` here; `AlgebraicGeometry.isQuasiAffineHom_iff` is `AlgebraicGeometry.stacksIsQuasiAffineHom_iff` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
