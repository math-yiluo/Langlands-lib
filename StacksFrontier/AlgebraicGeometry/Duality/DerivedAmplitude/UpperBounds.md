# Upper bounds for total right derived functors

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedAmplitude.UpperBounds`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any abelian category with a derived category, `isIso_homology_truncGE` and `isIso_homology_truncLE` show that the canonical truncation maps for the standard t-structure induce isomorphisms on cohomology in the retained degrees. For a scheme X, `isQuasicoherent_homology_truncGE` and `isQuasicoherent_homology_truncLE` show that both truncations of an object with quasi-coherent cohomology sheaves again have quasi-coherent cohomology: in each degree the cohomology is isomorphic to the original one or is zero (`stacks_isQuasicoherent_of_iso`, `isQuasicoherent_of_isZero`).

## Main results

Let F be an additive functor from 𝒪_X-modules to an abelian category B that has countable products and exact countable limits. Assume F preserves countable products and RF is a total right derived functor of F with respect to quasi-isomorphisms. Suppose the right derived functors RᵖF (`Functor.rightDerivedPlus`) vanish on quasi-coherent modules for p ≥ N, with N a natural number. For E in D(𝒪_X) with quasi-coherent cohomology sheaves:

- `isLE_rightDerivedFunctor_obj_of_isZero`: if E lives in degrees ≤ b, then RF(E) lives in degrees ≤ b + N − 1 (Tag 08D4, part (3), upper bound).
- `isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero`: the map Hⁱ(RF(E)) → Hⁱ(RF(τ_{≥ b−N+1}E)) induced by the truncation map is an isomorphism for i ≥ b (Tag 08D4, part (2)).

The derived category of 𝒪_X-modules is taken at the standard model `HasDerivedCategory.standard`.

The upper bound starts with objects concentrated in one degree, where it follows from the vanishing of RᵖF, and extends to bounded objects by truncation triangles. An object bounded only above is the derived limit of the tower of its truncations τ_{≥ −n}E (Tag 08D3); RF preserves this derived limit because F preserves countable products, and a derived limit loses one degree, giving the bound b + N. Splitting E by the truncation triangle at b recovers b + N − 1. The comparison follows by applying the upper bound to τ_{≤ b−N}E and the long exact cohomology sequence.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.13 | `isLE_obj_of_bounded` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedAmplitude/UpperBounds.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.isQuasicoherent_of_iso` is `AlgebraicGeometry.stacks_isQuasicoherent_of_iso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
