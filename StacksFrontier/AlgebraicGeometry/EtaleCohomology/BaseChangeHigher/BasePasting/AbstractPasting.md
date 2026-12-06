# Pasting bounded-below derived comparisons

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BasePasting.AbstractPasting`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider two squares of additive functors between abelian categories, composable along the base, with transformations τ₁ : F ⋙ G ⟶ G' ⋙ F' and τ₂ : F' ⋙ H ⟶ H' ⋙ F''. `pasteTrans` forms the transformation F ⋙ G ⋙ H ⟶ (G' ⋙ H') ⋙ F'' of the pasted rectangle. Assume the four horizontal functors G, G', H, H' are exact and the relevant categories have enough injectives. `derived_paste` identifies the bounded-below derived comparison of the rectangle (the imported `derived`, taken with the unit isomorphism of the exact functor as comparison) with the comparison for τ₁ carried by RH followed by the comparison for τ₂, read through the composition isomorphisms R(H ∘ G) ≅ RG ⋙ RH and R(H' ∘ G') ≅ RG' ⋙ RH'.

`compUnit`, with the instance `isRightDerivedFunctor_compUnit`, exhibits RF ⋙ RG as a right derived functor of degreewise F followed by RG, for any additive F and G. `exactUnitIso` is the derived-functor unit of an exact functor as an isomorphism, and `exactDerivedCompIso` is the isomorphism R(H ∘ G) ≅ RG ⋙ RH for exact G and H, described on localized complexes by `exactDerivedCompIso_hom_app_qh` through the iterated unit `iteratedUnit`.

The proof is a chase at a bounded-below complex: `firstStep` and `secondStep` cancel the units of RG and RH against the comparisons of the two squares, `pasteTail` assembles them, and `derived_paste_app` shows that both sides agree after precomposition with `compUnit`, which determines them. No invertibility of τ₁ or τ₂ is assumed or deduced. The statements are at the standard derived-category model, set as a local instance.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BasePasting/AbstractPasting.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 32 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.BaseChange.homologyFunctor_map_derived_paste_app`, `Stacks.Cohomology.BaseChange.isIso_derived_paste_app`, `Stacks.Cohomology.BaseChange.mapHomotopyCategoryPlus_map_hom`, `Stacks.Cohomology.BaseChange.map_mapHomotopyCategoryPlusCompIso_hom_comp`, `Stacks.Cohomology.BaseChange.map_mapHomotopyCategoryPlusCompIso_inv_comp`, `Stacks.Cohomology.BaseChange.unit_eq_comp_exactDerivedCompIso_inv'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
