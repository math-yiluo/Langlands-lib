# The Mayer–Vietoris triangle of a bounded below complex of injective sheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverTriangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of rings O, U and V opens with U ⊔ V = ⊤, and K a bounded below complex of injective sheaves of O-modules. Applying the Mayer–Vietoris short exact sequence 0 → M → M|ᵁ ⊕ M|ⱽ → M|ᵁ∩ⱽ → 0 of an imported file degreewise to K (M|ᵂ is restriction to W pushed forward back to X) gives a distinguished triangle of D⁺(O); the file proves the two-out-of-three consequence of this triangle, without stating the triangle as a declaration of its own.

## Main results

- `exists_plus_triangle`: for an abelian category C with a derived category, for a distinguished triangle of D(C) whose three vertices are bounded below there is a distinguished triangle of D⁺(C) with the same vertices; the statement records only the vertices, although the proof takes as morphisms the preimages of those of the given triangle. `exists_plus_triangle_of_degreewiseSplit`: a short complex of bounded below cochain complexes with a splitting in each degree gives a distinguished triangle of D⁺(C) on the images of the three complexes.
- `restrictionCoverSplitting`: for a ℤ-indexed cochain complex K of injectives, the Mayer–Vietoris short complex of K is split in each degree, since its first term is injective.
- `isIso_app_of_restrictionCover`: let Φ, Ψ be triangulated functors from D⁺(O) to a pretriangulated category, both commuting with the shift, and τ : Φ ⟶ Ψ a natural transformation compatible with the shift. If τ is invertible at the images in D⁺(O) (`plusQ`) of the restrictions of K to U, to V and to U ⊓ V, pushed forward to X, then τ is invertible at the image of K.

The last proof takes the triangle given by the degreewise split sequence and applies the two-out-of-three lemma `isIso_app_obj₁_of_triangle` of an imported file. The middle vertex is handled by `isIso_app_of_bicone`: a natural transformation of additive functors invertible at P and Q is invertible at the point of a binary bicone on P and Q whose two composites add up to the identity; `middleBicone` and `middleBicone_total` give that bicone for the middle term. `isIso_app_of_iso` (invertibility passes along isomorphic objects) and `comp_map_id_eq` are small helpers, and `abelianSheafOfModules` is a local instance that sheaves of O-modules form an abelian category.

## Watch for

The derived category of sheaves of O-modules is Mathlib's `HasDerivedCategory.standard` construction, made a local instance; spaces, rings and modules share one universe u. The bound below and the injectivity of the terms of K are both needed: the first for D⁺, the second for the splitting. The module docstring cites Tags 01EB and 08BV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/RestrictionCoverTriangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
