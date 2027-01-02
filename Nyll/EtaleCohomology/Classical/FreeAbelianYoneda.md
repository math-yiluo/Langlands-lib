# Free Abelian Yoneda

Module `Nyll.EtaleCohomology.Classical.FreeAbelianYoneda`.

The free abelian sheaves used in mathlib's `Sheaf.cohomologyPresheaf`
corepresent evaluation. We record this equivalence and its two naturalities
so that local lifting of sections can be applied to the actual Ext groups.

## Selected declarations

- `EtaleCohomology.freeAbelianSheafYonedaCoverIsColimit` (definition)
- `EtaleCohomology.sheafCohomologyOverEquiv` (definition)
- `EtaleCohomology.freeAbelianSheafYonedaHomEquiv_postcomp` (theorem)
- `EtaleCohomology.freeAbelianSheafYoneda_map_epi_of_cover` (theorem)
- `EtaleCohomology.freeAbelianSheafYonedaHomEquiv_apply` (theorem)
- `EtaleCohomology.freeAbelianSheafYonedaOverExtensionIso` (definition)
- `EtaleCohomology.freeAbelianSheafYonedaCoverCofork` (definition)
- `EtaleCohomology.freeAbelianSheafYonedaHomAddEquiv` (definition)
- `EtaleCohomology.freeAbelianSheafYoneda` (definition)
- `EtaleCohomology.freeAbelianSheafYonedaHomEquiv_precomp` (theorem)
- `EtaleCohomology.freeAbelianSheafYonedaHomEquiv` (definition)
- `EtaleCohomology.sheafCohomologyTerminalEquiv` (definition)
- `EtaleCohomology.freeAbelianSheafYonedaTerminalIso` (definition)

## Local dependencies

- `Nyll.SchemeTheory.Sheaves.OverExtension`

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/EtaleCohomology/Classical/FreeAbelianYoneda.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
