# Extension across one affine open

Module `StacksFrontier.AlgebraicGeometry.AffineExtend.Pair`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be quasi-coherent on X, let `U, V ⊆ X` be open with V affine, and suppose `U ∩ V` is quasi-compact with quasi-compact inclusion in V. Given `N₀ ⊆ F` quasi-coherent and of finite type on U, `exists_submodule_obj_eq_sup` gives a submodule `N ⊆ F` quasi-coherent and of finite type on `U ∪ V`, with the same sections as `N₀` on every open contained in U. No finiteness conclusion is made on `X \ (U ∪ V)`.

The proof applies `exists_isFiniteType_submodule_restrictTo_eq` on the affine scheme V to the restriction of `N₀` to V, prescribing it over `V.ι ⁻¹ᵁ U`, carries the result back to F by co-restriction, and glues it to `N₀` along the pair `{U, V}`; `coRestrict_obj_eq_of_restrictTo_eq` gives the agreement of sections over the opens inside `U ∩ V` that the glueing needs. The hypotheses of the affine case come from `isQuasicoherent_restrictTo_of_le` and `isFiniteType_restrictTo_of_le` (each property passes to a smaller open) and from `isQuasicoherent_restrictTo_restrictTo` and `isFiniteType_restrictTo_restrictTo` (a property over the image open `V.ι ''ᵁ W` holds over `W` for the restriction to V).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineExtend/Pair.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
