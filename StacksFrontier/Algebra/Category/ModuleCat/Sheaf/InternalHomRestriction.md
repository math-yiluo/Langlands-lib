# Internal Hom commutes with restriction to a localized site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `(C, O)` be a ringed site, `U` an object of `C`, and `F`, `G` sheaves of `O`-modules. The file proves that restricting the internal Hom `Hom_O(F, G)` to the localized site `C/U` gives the internal Hom of the restrictions.

## Main definitions and results

All in `Stacks.SheafOfModules.InternalHom`.

- `internalHomOverIso`: the isomorphism above, for a `RingedSite` `X`, an object `U` and sheaves of modules `F`, `G` in any module universe `m`.
- `internalHomOverIso_hom_app`: on sections over `V ⟶ U`, the isomorphism restricts a local morphism along the iterated-slice functor `(C/U)/V ⥤ C/V`; this identifies the isomorphism, not just its existence.
- `sliceModulesEquiv`: the equivalence between sheaves of modules on `C/V` and on `(C/U)/V`, induced by the iterated-slice equivalence of sites.
- `internalHomOverSection`, `internalHomOverSectionEquiv`, `internalHomOverIsoHom`: the comparison on sections over `V ⟶ U`, its bijectivity, and the comparison as a morphism of presheaves of modules.

## Proof

Sections of both sides over `V ⟶ U` are morphisms of restricted sheaves of modules, on `C/V` and on `(C/U)/V` respectively. The equivalence `(C/U)/V ≌ C/V` carries one set to the other; the comparison is already a map of presheaves of modules and is bijective on sections, since the equivalence and the forgetful functor from sheaves of modules are fully faithful.

## Watch for

- The internal Hom is the presheaf of modules `internalHom` of Tag 03EM (module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.InternalHom`), and the isomorphism is one of presheaves of modules; it is the isomorphism of sheaves because that tag shows the presheaf to be a sheaf. Restriction is that tag's `restrFun`.
- The module universe `m` is independent of the universes of the ringed site.

## References

Tag 0E8H (`internalHomOverIso`, `internalHomOverIso_hom_app`); Tag 03EM. See also the table of tags below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E8H](https://stacks.math.columbia.edu/tag/0E8H) | `internalHomOverIso` |  |
| [0E8H](https://stacks.math.columbia.edu/tag/0E8H) | `internalHomOverIso_hom_app` | canonical component on sections |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
