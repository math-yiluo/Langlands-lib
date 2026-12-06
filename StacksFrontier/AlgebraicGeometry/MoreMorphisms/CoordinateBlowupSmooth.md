# Affine blowup charts and change of coordinates

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CoordinateBlowupSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file constructs `blowupChartι`, the standard affine open immersion of the spectrum of the affine blowup algebra on an affine open, using the relative Proj chart. The composite to the original scheme is Spec of the canonical map of Γ(X, U) into its blowup algebra followed by the inclusion of U (`blowupChartι_comp_blowUpToBase`). The theorem `exists_mem_range_blowupChartι` gives a chart through every point of the blowup lying over the affine open, using any generating family of the ideal on that open: a projective point cannot contain all the degree-one generators (`exists_reesDegreeOne_span_not_mem`). This rests on the spanning lemma `reesDegreeOne_mem_of_span`: the degree-one element attached to a section is zero on zero, additive and semilinear over the base (`reesDegreeOne_zero`, `reesDegreeOne_add`, `reesDegreeOne_smul`), each checked by mapping to Γ(X, U), which is injective in degree one (`eq_of_mem_grading_one`).

The ring comparison lemmas transport an affine blowup algebra along compatible isomorphisms of the base rings and localizations. The maps and their inverses carry the generators of the affine blowup algebras into each other, giving a ring equivalence (`exists_ringEquiv_affineBlowupAlgebra`). The module docstring announces the ideal sheaf of a coordinate affine subspace and the smoothness of the blowup of affine space along it (Tag 0H1H); none of this is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CoordinateBlowupSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 19 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
