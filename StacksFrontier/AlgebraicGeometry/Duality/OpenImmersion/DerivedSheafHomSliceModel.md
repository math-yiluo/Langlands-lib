# Derived internal Hom on a slice over an open

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedSheafHomSliceModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open U of a scheme X, with derived categories at the local instance `HasDerivedCategory.standard` and with the sheafification hypotheses and finite-limit and finite-colimit preservation of slice restriction as standing assumptions, `Stacks.SheafOfModules.derivedOverFunctorEquiv` compares derived restriction to the slice site followed by the module-category equivalence with derived restriction to the open subscheme U. The underived comparison lifts through localization because restriction and the equivalence are exact; the instance `Stacks.SheafOfModules.overEquivFunctorAdditive` supplies additivity of the equivalence. `Stacks.SheafOfModules.derivedSheafHomSchemeRestriction` compares the restriction to U of R𝓗om_{𝒪_X}(K, L) with the derived internal Hom of the restricted complexes on the slice site, transported by that equivalence. It composes the model comparison with the slice-site restriction isomorphism. The right side is not expressed as the internal Hom functor of the open subscheme itself. The module docstring also lists the naturality of this comparison in each variable, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedSheafHomSliceModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedSheafHomSchemeRestriction_natural_left`, `Stacks.SheafOfModules.derivedSheafHomSchemeRestriction_natural_right`, `Stacks.SheafOfModules.restrictFunctor_map_comp_symm_trans_mapIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
