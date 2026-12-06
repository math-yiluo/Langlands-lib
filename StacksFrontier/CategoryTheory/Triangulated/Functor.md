# Connecting morphisms for δ-functors

Module `StacksFrontier.CategoryTheory.Triangulated.Functor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a functor `G : 𝒜 ⥤ 𝒟` from a category with zero morphisms to a pretriangulated category, `DeltaFunctorStructure G` assigns to every short exact sequence `S`, written `0 ⟶ A ⟶ B ⟶ C ⟶ 0`, a connecting morphism `δ hS : G(C) ⟶ G(A)⟦1⟧`. The triangle `(G(A), G(B), G(C), G(a), G(b), δ hS)` must be distinguished (`distinguished`), and `δ h₁ ≫ (G.map φ.τ₁)⟦1⟧' = G.map φ.τ₃ ≫ δ h₂` must hold for every morphism `φ` of short exact sequences (`δ_naturality`). The octahedron axiom is not assumed. A δ-functor is thus a structure on `G`, not a property of it.

For abelian `𝒜`, `DeltaFunctorStructure.comp` composes a δ-functor `G` with a triangulated functor `F : 𝒟 ⥤ 𝒟'` that commutes with the shift: `G ⋙ F` is a δ-functor whose connecting morphism is `F.map (δ hS)` followed by the component at `G(A)` of `F.commShiftIso 1` (the lemma `comp_δ`). Distinguishedness comes from `F.map_distinguished`, naturality from the naturality of that shift isomorphism.

The module docstring also announces precomposition with an exact functor of abelian categories and a notion of faithful triangulated functor; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0150](https://stacks.math.columbia.edu/tag/0150) | `DeltaFunctorStructure` |  |
| [0151](https://stacks.math.columbia.edu/tag/0151) | `DeltaFunctorStructure.comp` | (1) |
| [05QY](https://stacks.math.columbia.edu/tag/05QY) | `CategoryTheory.Functor.IsTriangulated.instAdditive` |  |
| [0145](https://stacks.math.columbia.edu/tag/0145) | `CategoryTheory.IsTriangulated` | triangulated category: TR4 (the octahedron axiom) on top of `Pretriangulated` (TR1-TR3); `Octahedron.m₁, m₃` are the maps `a, b` of TR4 |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Functor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 8 are kept. The 43 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
