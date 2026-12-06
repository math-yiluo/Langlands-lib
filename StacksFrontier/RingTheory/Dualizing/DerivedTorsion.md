# Derived power torsion for a finitely generated ideal

Module `StacksFrontier.RingTheory.Dualizing.DerivedTorsion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be a finitely generated ideal of a commutative ring `A`. An `A`-module is `I`-power torsion if every element is killed by some power of `I`.

## Main definitions and results

The comparison:

- `Dualizing.powerTorsionModuleProperty` (indexed by a proof that `I` is finitely generated) and `Dualizing.PowerTorsionModule`: the `I`-power-torsion modules, a Serre subcategory (`powerTorsionModuleProperty_isSerreClass`) whose inclusion preserves finite limits and colimits.
- `Dualizing.derivedPowerTorsionProperty`, `Dualizing.PowerTorsionDerivedCategory`: the full subcategory of `D(A)` of objects all of whose cohomology modules are `I`-power torsion.
- `Dualizing.powerTorsionComparison` (Stacks Tag 0A6N): the functor from the derived category of `I`-power-torsion modules to that subcategory, the derived inclusion lifted through it; it lands there by `Dualizing.mapDerivedCategoryHomologyIso` (an exact functor commutes with cohomology on derived categories). `powerTorsionComparisonCompInclusionIso` records the factorization.

Local cohomology, with modules in universe `max u v`:

- `Dualizing.IPowerTorsionModule`, `Dualizing.powerTorsionFunctor`: the torsion category and the functor `Γ_I` sending `M` to its `I`-power-torsion submodule (`Ideal.primaryComponent`); `Dualizing.powerTorsionAdjunction`: the inclusion is left adjoint to `Γ_I`, with counit `Dualizing.powerTorsionCounit`, the inclusion of the submodule.
- `Dualizing.derivedPowerTorsion`: `RΓ_I`, the total right derived functor of `Γ_I`, which exists by K-injective resolutions; `Dualizing.derivedPowerTorsionUnit` is its derived unit.
- `Dualizing.IsCanonicalDerivedPowerTorsionCounit`: the condition on a map `RΓ_I ⋙ ι ⟶ 𝟭` that its composite with the derived unit is the degreewise torsion inclusion `Dualizing.powerTorsionHomotopyInclusion`.
- `Dualizing.derivedInclusion_adj_derivedPowerTorsion` (Stacks Tag 0A6L): there is an adjunction (derived inclusion) `⊣ RΓ_I` whose counit satisfies that condition. The adjunction on homotopy categories (`mapHomotopyCategoryAdjunction`) is derived on both sides: the right adjoint's values are computed at K-injective resolutions, and the exact inclusion needs no deriving.

The module docstring also announces the comparison of `Hom` and `Ext¹` (Stacks Tag 0A6P) and the criterion that the comparison functor is not an equivalence; the file does not hold them, and nothing here says whether `powerTorsionComparison` is an equivalence.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A6N](https://stacks.math.columbia.edu/tag/0A6N) | `powerTorsionComparison` |  |
| [0A6L](https://stacks.math.columbia.edu/tag/0A6L) | `derivedInclusion_adj_derivedPowerTorsion` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedTorsion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 25 are kept. The 10 left out are not needed by the results for which the extract is made: `Dualizing.bijective_derivedInclusion_map_singleFunctor`, `Dualizing.bijective_mapExtAddHom_of_fullyFaithful_mapDerivedCategory`, `Dualizing.bijective_mapExt_one_powerTorsionModule`, `Dualizing.bijective_mapExt_powerTorsionModule_of_isEquivalence`, `Dualizing.fullyFaithful_mapDerivedCategory_inclusion_of_powerTorsionComparison`, `Dualizing.injective_mapExt_one_powerTorsionModule`, `Dualizing.mapExtClass_fullSubcategory`, `Dualizing.not_isEquivalence_powerTorsionComparison_of_not_surjective_mapExt`, `Dualizing.powerTorsionAdjunction_counit`, `Dualizing.surjective_mapExt_one_powerTorsionModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
