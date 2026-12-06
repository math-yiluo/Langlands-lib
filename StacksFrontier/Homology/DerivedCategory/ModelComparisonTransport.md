# Transporting right derived functors between models

Module `StacksFrontier.Homology.DerivedCategory.ModelComparisonTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L₁ : K ⥤ D₁` and `L₂ : K ⥤ D₂` be localization functors for the same class W, `G : D₁ ⥤ D₂` and `J : E₁ ⥤ E₂` equivalences, and `hG : L₁ ⋙ G ≅ L₂`.

- `StacksDraft.DerivedModel.transportRightDerivedUnit` turns `α₂ : F₂ ⟶ L₂ ⋙ RF₂` into `F₂ ⟶ L₁ ⋙ (G ⋙ RF₂)` using `hG`.
- `isRightDerivedFunctor_comp_isEquivalence`: if `RF₂` is a right derived functor of `F₂` along `L₂`, then `G ⋙ RF₂` is one along `L₁` with this unit. The proof rewrites both as left Kan extensions and applies `Functor.isLeftKanExtension_iff_precomp_equivalence`, whose coherence condition holds by the definition of the unit.
- `rightDerivedModelIso`: if moreover `RF₁` is a right derived functor of `F₁` along `L₁` and `F₁ ⋙ J ≅ F₂`, then `RF₁ ⋙ J ≅ G ⋙ RF₂`, by uniqueness of right derived functors (`Functor.rightDerivedNatIso`).

For a Grothendieck abelian category C, `shrinkComparisonQhIso` identifies `Qh` of the locally small model `Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian` with `Qh` of `HasDerivedCategory.standard` followed by `(Stacks.Injectives.grothendieckModelEquiv C).functor`. It is obtained by `Quotient.natIsoLift` from the equality of the two functors `Q` out of cochain complexes.

The module docstring also announces an equality of the objects of the two models, invertibility criteria, a bijection on morphisms, the comparison for `D(𝒪_X)`, left derived transport and its use for derived pushforward and pullback, none of which is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/ModelComparisonTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 4 are kept. The 10 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedModel.derivedCategory_eq_standard`, `StacksDraft.DerivedModel.derivedPullbackModelIso`, `StacksDraft.DerivedModel.derivedPushforwardModelIso`, `StacksDraft.DerivedModel.isIso_shrinkComparison_functor_map_iff`, `StacksDraft.DerivedModel.isIso_shrinkComparison_inverse_map_iff`, `StacksDraft.DerivedModel.isLeftDerivedFunctor_comp_isEquivalence`, `StacksDraft.DerivedModel.leftDerivedModelIso`, `StacksDraft.DerivedModel.schemeModulesComparison`, `StacksDraft.DerivedModel.shrinkComparisonHomEquiv`, `StacksDraft.DerivedModel.transportLeftDerivedCounit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
