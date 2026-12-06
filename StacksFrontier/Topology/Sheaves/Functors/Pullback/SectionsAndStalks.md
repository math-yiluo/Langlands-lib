# Sections and stalks of an inverse image sheaf

Module `StacksFrontier.Topology.Sheaves.Functors.Pullback.SectionsAndStalks`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a continuous map and F a sheaf on Y with values in a concrete category C that has all limits and colimits and whose forgetful functor preserves limits and filtered colimits and reflects isomorphisms (for instance sets or abelian groups); X and Y live in the universe of the morphisms of C. The inverse image f⁻¹F is Mathlib's `TopCat.Sheaf.pullback C f`. In `Stacks.Topology`:

- `inverseImagePresheaf f F` is the presheaf inverse image of F, and `sheafPullbackPresheafIso` identifies the presheaf underlying f⁻¹F with the sheafification of that presheaf inverse image.
- `ambientStalkHom f F x` is the stalk map F_{f(x)} ⟶ (f⁻¹F)_x: Mathlib's presheaf stalk comparison followed by the passage from a presheaf to its sheafification on stalks. The instance `isIso_ambientStalkHom` says it is an isomorphism (Tag 008H), since both steps are; `ambientStalkHom_injective` records injectivity on elements.
- For opens U ⊆ Y and V ⊆ f⁻¹U, `ambientSection f F h` is the map F(U) ⟶ (f⁻¹F)(V): the unit of the presheaf adjunction between inverse image and pushforward, restriction from f⁻¹U to V, the map to the sheafification, and the identification above.

## Main results

- `germ_ambientSection`: for x ∈ V and s ∈ F(U), the germ at x of the image of s in (f⁻¹F)(V) is `ambientStalkHom f F x` applied to the germ of s at f(x).
- `ambientSection_map` and `ambientSection_map_apply`: for U′ ⊆ U with V contained in f⁻¹U′, restricting s to U′ first gives the same section of f⁻¹F over V, as an equality of morphisms and on elements respectively. The proof is the naturality of the adjunction unit.
- `exists_ambientSection_germ`: every element of (f⁻¹F)_x is the image under `ambientStalkHom` of the germ at f(x) of a section of F over some open neighbourhood of f(x), because the stalk map is bijective on elements.

## Watch for

The module docstring also lists, among its main results, a comparison of the units of the two models of the inverse image; it is not in the file.

The module docstring cites Tags 008H and 09V3.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Functors/Pullback/SectionsAndStalks.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Topology.unit_comp_map_pullbackIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
