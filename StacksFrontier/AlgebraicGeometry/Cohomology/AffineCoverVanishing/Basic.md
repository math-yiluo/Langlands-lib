# Cohomology vanishing for intersection-stable affine covers

Module `StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a quasi-coherent module `F`, `isZero_cohomologyPresheaf_of_infClosed_cover` applies to a property of opens that implies affineness and is preserved by intersection. If `W` is a union of `t` opens with this property, the cohomology presheaf of `F` evaluated at `W` is zero in degrees `n ≥ t`. The cohomology presheaf is Mathlib's, of the underlying sheaf of abelian groups, and `HasExt.{u}` for abelian sheaves on X is assumed. The bound is on the given family; the statement requires the intersection-stable property, not merely a finite affine cover.

The proof inducts on the number of opens using the Mayer–Vietoris sequence. Separate one open from the union of the others; the overlap is covered by intersections with that open, with one fewer member than the original family. Its cohomology vanishes in the preceding degree by induction. The other terms vanish by induction and affine vanishing. The empty-cover case uses `isZero_hgroup_bot`, and `isZero_hgroup_iff_isZero_cohomologyPresheaf` relates the vanishing of the derived-functor cohomology `Hgroup` of module sheaves to that of the cohomology presheaf.

The module docstring also announces vanishing above the size of a finite affine cover of a scheme with affine diagonal and above the affine covering number; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AffineCover.isZero_cohomologyPresheaf_of_affineCoveringNumber_le`, `Stacks.Cohomology.AffineCover.isZero_cohomologyPresheaf_top_of_affine_cover`, `Stacks.Cohomology.AffineCover.isZero_cohomology_of_finite_affine_cover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
