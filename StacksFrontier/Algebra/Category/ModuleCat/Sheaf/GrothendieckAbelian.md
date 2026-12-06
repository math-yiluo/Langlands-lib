# Sheaves of modules are Grothendieck abelian, with independent universes

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be small in universe `u`, and let the presheaf of rings `R` have values in universe `r`. For a presheaf of types `F` in universe `t`, `PresheafOfModules.freeObjU R F` has sections `F(U) →₀ R(U)`, in universe `max r t`. Restriction transports the indices by the map of `F` and the coefficients by the ring homomorphism, using `Finsupp.mapDomainMapRange`. A natural family of images of the generators gives the map `PresheafOfModules.freeObjDescU` out of this free presheaf.

In module universe `max u r t`, `PresheafOfModules.freeYonedaU R X` applies the construction to a universe-lifted representable presheaf. By `exists_freeYonedaU_hom`, every section over `X` is the image of its distinguished generator under a morphism. These free objects therefore separate morphisms (`PresheafOfModules.freeYonedaU_isSeparating`); their coproduct gives `PresheafOfModules.hasSeparatorU`, assuming the corresponding discrete colimits in abelian groups.

For a sheaf of rings on a Grothendieck topology `J` on `C`, with weak sheafification for abelian groups and locally bijective weak equivalences in universe `max u r t`, `SheafOfModules.hasSeparatorU` transports the separator by the sheafification adjunction. Combining this with AB5 and filtered colimits gives `SheafOfModules.isGrothendieckAbelianU`.

The module universe contains the site and ring universes. The enough-injectives statements mentioned in the module docstring are not stated here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.2.2.2 | `mapDomainMapRange` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GrothendieckAbelian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 15 are kept. The 9 left out are not needed by the results for which the extract is made: `Finsupp.mapDomainMapRange_comp`, `Finsupp.mapDomainMapRange_id`, `PresheafOfModules.freeAbPresheafU_map_apply`, `PresheafOfModules.freeAbPresheafU_map_single`, `PresheafOfModules.instSmallOfObjFreeYonedaU`, `SheafOfModules.enoughInjectivesU`, `SheafOfModules.enoughInjectives_opens`, `SheafOfModules.hasSheafify_opens`, `SheafOfModules.wEqualsLocallyBijective_opens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
