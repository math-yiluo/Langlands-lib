# The ratio locus of a graded ring

Module `StacksFrontier.AlgebraicGeometry.ProjShared.InvertibleLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In Proj of a nonnegatively graded commutative ring A, `ratioLocus` at natural degree difference d is the union of the opens D₊(fg) with homogeneous f and g, deg f = deg g + d. `mem_ratioLocus_iff` describes its points by pairs of such elements both outside the homogeneous prime.

For a homogeneous h of degree n with n dividing d, `basicOpen_le_ratioLocus` puts D₊(h) inside the locus by using h and a suitable higher power of h as the pair. In particular, the ratio locus is the whole Proj if the degree-d standard opens cover (`ratioLocus_eq_top_of_iSup_basicOpen_eq_top`). If the degree-one part generates the ring over degree zero then `ratioLocus_eq_top_of_adjoin_degree_one` gives the whole Proj for every d, since the degree-one opens cover. These are statements about opens, rather than the sheaf-theoretic characterization of Tag 01MU. The module docstring also announces the locus for d = 0, monotonicity along divisibility and a converse inclusion toward Tag 01MU; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjShared/InvertibleLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjShared.basicOpen_le_basicOpen_of_pow_eq_mul_pow`, `Stacks.AlgebraicGeometry.ProjShared.basicOpen_le_ratioLocus_of_pow_eq_mul_pow`, `Stacks.AlgebraicGeometry.ProjShared.basicOpen_mul_le_ratioLocus`, `Stacks.AlgebraicGeometry.ProjShared.ratioLocus_mono_dvd`, `Stacks.AlgebraicGeometry.ProjShared.ratioLocus_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
