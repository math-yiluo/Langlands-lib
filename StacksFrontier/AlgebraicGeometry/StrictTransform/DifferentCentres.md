# Vanishing of supported sections under open restriction

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.DifferentCentres`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two lemmas on sections of a sheaf of modules supported in a subset, both in the namespace `AlgebraicGeometry.Scheme.Modules`.

- `supportedSections_eq_zero_of_restrict_open`: let `G` be an `𝒪_X`-module, `Z ⊆ X` a subset and `U ⊆ X` an open. If the restriction `G|_U` has no nonzero section, over any open of `U`, supported in `ι⁻¹(Z)` (with `ι : U → X` the inclusion), then every section of `G` over `U` supported in `Z` is zero. The proof moves the section to the top open of `U` and compares germs through the stalk isomorphisms `restrictStalkNatIso`.
- `supportedSections_restrict_pullback_eq_zero`: let `p : X ⟶ Y`, `Z ⊆ Y`, and `F` an `𝒪_Y`-module with no nonzero section, over any open, supported in `Z`. If `U ⊆ X` is an open such that the composite `U → X → Y` is an open immersion, then `(p^*F)|_U` has no nonzero section supported in the inverse image of `Z`. The proof applies `supportedSections_eq_zero_of_pullback` to the composite and transfers the result along the isomorphism from `(p^*F)|_U` to the pullback of `F` along the composite. The map `p` itself need not be an open immersion.

The module docstring announces the comparison of strict transforms in two centres differing by an effective Cartier divisor (Tag 080H part (2)) and the identification of base changes it uses; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/DifferentCentres.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.supportedSections_eq_zero_of_pullback_on_open`, `Stacks.StrictTransform.exists_baseChange_iso_sheaf_iso_mul`, `Stacks.StrictTransform.exists_sheaf_iso_of_preimage_exceptionalPreimage_union`, `Stacks.StrictTransform.mulBaseChangeIso`, `Stacks.StrictTransform.mulBaseChangeIso_hom_fst`, `Stacks.StrictTransform.mulBaseChangeIso_hom_snd`, `Stacks.StrictTransform.mulBaseChangeIso_preimage_exceptionalPreimage`, `Stacks.StrictTransform.supportedSections_pullback_fst_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
