# Totalization of a double complex supported in one row

Module `StacksFrontier.Algebra.Homology.TotalSingleRow`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex `W` in a preadditive category with a zero object, `singleRow W q` places its `p`-th term in bidegree `(p, q)`. Assuming this double complex has a total complex, `totalSingleRowUnit` is a morphism `W⟦-q⟧ ⟶ Tot(singleRow W q)`, an isomorphism by `isIso_totalSingleRowUnit`. Its degree-`n` component identifies `W^{n-q}` with the sole surviving summand, then includes it with sign `(-1)^{qn}`. The sign reconciles the differential `(-1)^q d_W` of the shifted complex with the unsigned horizontal differential of the row. The other summands vanish, so the unsigned inclusions are invertible in every degree, with inverse `totalSingleRowDesc`, and so are the signed ones. In an abelian category, a shift of an acyclic complex is acyclic (`acyclic_shiftFunctor_obj`), hence so is this total complex when `W` is acyclic (`acyclic_total_singleRow`).

The file also proves `ιTotal_d_up_ℤ'`, the differential of a total complex on one summand with explicit successor indices, and `singleMapHomologicalComplex_naturality`, the naturality in the functor of placing an object in a single degree.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/TotalSingleRow.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `StacksDraft.TotalSingleRow.finite_not_isZero_singleRow`, `StacksDraft.TotalSingleRow.hasTotal_singleRow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
