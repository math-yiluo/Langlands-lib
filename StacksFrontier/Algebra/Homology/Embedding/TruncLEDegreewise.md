# Degreewise behavior away from a truncation boundary

Module `StacksFrontier.Algebra.Homology.Embedding.TruncLEDegreewise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let K be a homological complex with homology in every degree, in a category with a zero object and zero morphisms, and e an embedding of complex shapes. When `e.IsTruncGE` holds, `stacks_isIso_πTruncGE_f` makes the projection `K.πTruncGE e` from K to `K.truncGE e` invertible in each degree e.f i with i not a boundary degree for `e.BoundaryGE`. Dually, when `e.IsTruncLE` holds, `stacks_isIso_ιTruncLE_f` gives the same for the inclusion `K.ιTruncLE e` in degrees e.f i with i not in `e.BoundaryLE`, by passing to the opposite category. For integer cochain complexes, `isIso_ιTruncLE_f_of_lt` and `epi_ιTruncLE_f_of_lt` state that τ≤ⁿK → K is an isomorphism and hence an epimorphism in every degree i < n. These do not assert the same at i = n. The corresponding statement for the projection K → τ≥ⁿK in degrees i > n, listed in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Embedding/TruncLEDegreewise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `CochainComplex.isIso_πTruncGE_f_of_lt`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `HomologicalComplex.isIso_ιTruncLE_f` is `HomologicalComplex.stacks_isIso_ιTruncLE_f` here; `HomologicalComplex.isIso_πTruncGE_f` is `HomologicalComplex.stacks_isIso_πTruncGE_f` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
