# A uniform cohomology bound on inverse images of basis opens

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.PreimageUniformBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-compact, quasi-separated morphism `f : X ⟶ S` with `S` quasi-compact, `exists_isZero_hgroup_preimage_of_isBasis` produces a basis of affine opens of `S` and one natural number `N` such that `H^p(f⁻¹(V),F)=0` whenever `V` is a basis open, `F` is quasi-coherent, and `p ≥ N`. The bound does not depend on `F` or the basis open, and quasi-separatedness of all of `X` is not required.

Choose a finite affine cover of `S` and a finite affine cover of the inverse image of each member. Use affine opens subordinate to the cover of `S` as a basis (`isBasis_affineOpen_le_cover`). For an affine `V` inside one such member, intersecting an affine open over that member with `f⁻¹(V)` preserves affineness, because the restriction of f to a morphism between those affine opens is affine (`isAffineOpen_inf_preimage_of_le_preimage`). Therefore restriction to `f⁻¹(V)` cannot increase the affine covering numbers of the finite intersections used in the separated-cover bound (`minimalAffineCoverCardinality_inf_preimage_le`, for a quasi-compact open).

The proof takes the maximum over the finite cover of the base of the size of each chosen inverse-image cover plus the maximum affine covering number of its intersections. The quasi-separatedness needed to keep intersections quasi-compact holds within the preimage of each affine member by quasi-separatedness of `f`, and `isCompact_finset_inf` keeps nonempty finite intersections there quasi-compact. The finite-cover vanishing criterion then applies uniformly.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.1.3 | `isBasis_affineOpen_le_cover` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/PreimageUniformBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
