# Cohomology bounds from finite separated open covers

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.SeparatedCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `F`, the theorem `isZero_cohomologyPresheaf_of_finset_separated_cover` bounds cohomology on the intersection of an open `T` with the union of a finite family of separated opens `Vᵢ`. Suppose the intersections of `T` with finite intersections of the `Vᵢ` are quasi-compact. A bound `d` works if for every subfamily `J` of the finite family, the cardinality of `J` plus the minimal affine covering number of `T ∩ ⋂_{i∈J} Vᵢ`, minus one in natural numbers, is at most `d`. Then the cohomology presheaf is zero there in every degree at least `d`.

For a single quasi-compact separated open U, `isZero_cohomologyPresheaf_of_isSeparated_of_isCompact` gives vanishing in degrees at least the affine covering number of U: affine opens inside U have affine intersections (`isAffineOpen_inf_of_le_isSeparated`), and the bound for intersection-stable affine covers applies. `isSeparated_inf_right` shows that opens of a separated open are separated. For a union, use Mayer–Vietoris inductively: separating one member makes the overlap a cover with the threshold lowered by one, supplying the preceding-degree vanishing needed for exactness.

`isZero_cohomologyPresheaf_of_finset_cover` obtains the compact-intersection hypotheses from quasi-separatedness of the scheme and quasi-compactness of `T` and of all the members. `isZero_cohomologyPresheaf_of_finset_cover_of_inter_isCompact` instead uses a local intersection hypothesis: each quasi-compact open inside `T` meets each member in a quasi-compact open; its hypothesis that the members are quasi-compact is not used. In all of these, the cohomology presheaf is Mathlib's, of the underlying sheaf of abelian groups.

The module docstring also announces the vanishing above the bound attached to a finite cover of a quasi-compact quasi-separated scheme by quasi-compact separated opens, stated for the whole scheme; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/SeparatedCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AffineCover.isZero_cohomology_of_degree_ge_separatedCoverBound`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
