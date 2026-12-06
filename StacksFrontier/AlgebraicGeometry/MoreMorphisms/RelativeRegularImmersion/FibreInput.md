# Fibre regular generators for a syntomic quotient of a smooth algebra

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.FibreInput`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_isRegular_fibre_of_smooth_of_syntomic`: let a smooth A-algebra B surject onto a syntomic A-algebra C by an A-algebra map, and let q be a prime of B containing the kernel. There is a finite family of kernel elements, all in q, whose images in the local fibre ring of B at q form a regular sequence. They generate the image of the localized kernel modulo the extended contraction of q to A. The proof uses smoothness to make the fibre ambient local ring regular and syntomicity for the complete-intersection condition on the fibre quotient, gets a generating regular sequence from Tag 00SF, then lifts it to the kernel up to unit multiples. It is a fibre assertion, not a presentation by a regular sequence on B itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/FibreInput.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RingTheory.SpreadingOut.isWeaklyRegular_of_forall₂_unit_mul`, `Stacks.RingTheory.SpreadingOut.ofList_eq_of_forall₂_unit_mul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
