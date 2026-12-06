# Cohomology of maps of triangles and mapping cones

Module `StacksFrontier.Homology.HomotopyCategoryFiveLemma`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be an abelian category and `φ : S ⟶ T` a morphism of distinguished triangles in the homotopy category of `ℤ`-indexed cochain complexes in `C`, with `Hⁱ` the cohomology functors.

- `isIso_homology_of_homotopyTriangleMorphism` (four lemma): `Hⁱ(φ₃)` is an isomorphism if `Hⁱ(φ₁)` is epic, `Hⁱ(φ₂)` an isomorphism, `Hⁱ⁺¹(φ₁)` an isomorphism and `Hⁱ⁺¹(φ₂)` monic.
- `epi_homology_of_homotopyTriangleMorphism`: `Hⁱ(φ₃)` is epic if `Hⁱ(φ₂)` is epic, `Hⁱ⁺¹(φ₁)` epic and `Hⁱ⁺¹(φ₂)` monic.

Both apply the four lemma, resp. its epimorphism half, in `C` to rows built from the long exact cohomology sequences of the two triangles, with `φ` and the naturality of the connecting morphism giving the map of rows.

If `C` also has a zero object and `H` is a homotopy `γ ≫ β ∼ α ≫ f` for `γ : P ⟶ E`, `f : A ⟶ B`, `α : P ⟶ A`, `β : E ⟶ B`, then `isIso_homologyMap_mappingCone_of_homotopy` and `epi_homologyMap_mappingCone_of_homotopy` give the same two tests, with `α` and `β` in place of `φ₁` and `φ₂` and `homologyMap`, for the map `mappingCone.mapOfHomotopy H : mappingCone γ ⟶ mappingCone f`. They apply the first two results to the induced morphism of mapping-cone triangles. The module docstring calls these the homological input of Tag 08CD.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomotopyCategoryFiveLemma.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
