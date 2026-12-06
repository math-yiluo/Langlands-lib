# Left exactness of the direct image of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let v : (C,J) → (D,K) be continuous and φ : S → v_*R a map of sheaves of rings on (C,J). Then `SheafOfModules.preservesFiniteLimits_pushforward` says that direct image of R-modules along φ is left exact, with module universe independent of ring universe. The underlying abelian-sheaf functor reflects limits and takes direct image to restriction along vᵒᵖ. That restriction preserves finite limits because limits of presheaves are computed pointwise. Almost cocontinuity of v is not assumed and right exactness is not proved here; this is the left-exact half of [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD) for module sheaves.

Separately, `GrothendieckTopology.hasSheafify_addCommGrpCat` gives sheafification of abelian-group presheaves in universe w on a site with object and morphism universes u and v, if max(u,v) ≤ w. The inequality puts an essentially small model of the site in the carrier universe, so the essentially-small sheafification theorem applies. The module docstring also lists results on arbitrary limits, finite coproducts of module sheaves and the identification of the maps inverted by sheafification, none of which is in the file. The left exactness of the direct image of sheaves with values in an arbitrary category, which the docstring lists first, is imported from `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Relocalization` and used here, not declared.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.2.1 | `preservesFiniteLimits_pushforward` | more general |
| SGA | 4 IV 13.6 | `preservesFiniteLimits_pushforward` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `CategoryTheory.GrothendieckTopology.isLocallyInjective_toPlus_of_univLE`, `CategoryTheory.GrothendieckTopology.isLocallyInjective_toSheafify_type_of_univLE`, `CategoryTheory.GrothendieckTopology.isLocallySurjective_toPlus_of_univLE`, `CategoryTheory.GrothendieckTopology.isLocallySurjective_toSheafify_type_of_univLE`, `CategoryTheory.GrothendieckTopology.preservesSheafification_forget_addCommGrpCat`, `CategoryTheory.GrothendieckTopology.toPlus_comp_toPlus`, `CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat`, `SheafOfModules.hasFiniteCoproducts`, `SheafOfModules.preservesLimitsOfSize_pushforward`, `SheafOfModules.preservesLimitsOfSize_toSheaf`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
