# Restriction of sheaves of modules between slice sites preserves colimits

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a functor H : C ⥤ D between sites that is both continuous and cocontinuous, and a morphism of sheaves of rings φ : S ⟶ H_* R, restriction of sheaves of R-modules along H with scalars restricted along φ preserves colimits of size `w`, the universe of module sections.

`Stacks.SheafOfModules.sheafificationWhiskerIso` shows that sheafification of abelian presheaves commutes with restriction along H. The universal property gives the comparison; restriction preserves local injectivity and surjectivity, so the comparison becomes an isomorphism. Because sheafification is a reflection, the comparison implies that restriction of abelian sheaves preserves these colimits (`sheafPushforward_preservesColimits`). The forgetful functor to abelian sheaves preserves colimits and reflects isomorphisms, giving the module version `pushforward_preservesColimits`.

`overMap_preservesColimits` applies this to restriction between the slices over Y and X along an arrow X ⟶ Y. Both sites in the general theorem, or both slice sites in the specialization, must admit weak sheafification for abelian groups in universe `w`, inverting exactly the locally bijective morphisms. The ring universe may differ.

The module docstring also announces comparisons with an iterated slice and covering lemmas, which are not proved here. See Tags 03DB and 04IX.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.coversTop_over_of_ofArrows_mem`, `Stacks.SheafOfModules.coversTop_ulift_self`, `Stacks.SheafOfModules.isColimitCofanTransport`, `Stacks.SheafOfModules.sliceEquiv`, `Stacks.SheafOfModules.sliceEquivObjIso`, `Stacks.SheafOfModules.sliceEquivUnitIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
