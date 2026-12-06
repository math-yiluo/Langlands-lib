# A surjective dg cover by two-generator cells

Module `StacksFrontier.Algebra.DifferentialGraded.NativeCover.SurjectiveCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a right differential graded module over a DG algebra A over a commutative ring R, in the presentation with explicit carrier and grading parameters. For each homogeneous element m of degree k of M, take two generators x and y of degrees k and k+1 with d x = y and d y = 0. The cover sends x to m and y to d m. The construction takes the two direct sums indexed by homogeneous elements and uses their product as the carrier of the module `SurjCover.coverDG`; the cover map is `SurjCover.coverHom`. The differential has the two signed shift differentials on its diagonal and the map from the x-part to the y-part as its off-diagonal term. The diagonal shift signs cancel in the square of the differential; the chain-map conditions follow from the formulas on the two kinds of generator and the Leibniz rule.

The cover is surjective because the homogeneous elements generate M additively (`coverHom_surjective`). The inclusion of the y-part and projection onto the x-part form an admissible short exact sequence (`admissibleSES_cover`): both are chain maps, its ends are direct sums of shifts, and the obvious splitting preserves the grading and right action, not necessarily the differential. The data is packaged in `DifferentialGraded.NativeCover.exists_surjective_cover_data` and its alias `exists_surjective_cover`, with all new carriers in the maximum of the universes of A and M. Lifting cocycles is the separate construction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/NativeCover/SurjectiveCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
