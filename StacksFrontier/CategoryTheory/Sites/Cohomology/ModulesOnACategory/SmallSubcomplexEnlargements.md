# Enlarging to contain sections and a chain map

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.SmallSubcomplexEnlargements`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of rings on a category C, sections of complexes of presheaves of O-modules being counted by `complexSectionSize` and `presheafSectionFamilySize`.

- `exists_subcomplex_containing_sections` (Tag 0GYX, presheaf model): there is a cardinal κ, depending only on C and O, such that every family Ω of sections of a complex F lies in the image of a monic subcomplex H ⟶ F with at most max(κ, |Ω|) sections. It transports the chaotic-site bound across `chaoticComplexEquivalence`; `sectionFamilySize_eq_presheaf` matches the two counts of a family.
- `exists_hom_of_sectionwise_mem_range`: a map g : S ⟶ F whose sections lie sectionwise in the image of a monomorphism h : H ⟶ F factors as k ≫ h = g.
- `exists_enlargement_containing_sections`: there is κ such that every map g : S ⟶ F factors through a monic subcomplex H ⟶ F containing Ω, with at most max(κ, max(|S|, |Ω|)) sections.

For the last, the section images of g are added to the input family; the two family sizes and the infinite bound max(ℵ₀, κ) control the enlarged subcomplex, and sectionwise containment gives a chain map, built degreewise by `PresheafOfModules.factorThru` and checked against the differentials by cancelling the monic inclusion.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYX](https://stacks.math.columbia.edu/tag/0GYX) | `exists_subcomplex_containing_sections` | presheaf model |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallSubcomplexEnlargements.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
