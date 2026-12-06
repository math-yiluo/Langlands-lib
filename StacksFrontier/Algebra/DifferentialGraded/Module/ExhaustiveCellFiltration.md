# Left orthogonality from an exhaustive cell filtration

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ExhaustiveCellFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring and M a right DG A-module with the triangular cell data `DifferentialGradedModule.ExhaustiveCellData` (defined in `GradedCellFiltration`): the underlying graded module of M is a direct sum ⨁_{m ∈ ℕ} L_m of DG modules, each left orthogonal to the acyclic objects of the homotopy category, and the differential preserves the vanishing of the coordinates of index ≥ k and acts on the top coordinate by the differential of that piece. No index is required beyond which all coordinates vanish.

`DifferentialGradedModule.leftOrthogonal_acyclic_of_exhaustiveCellData` proves that M is then left orthogonal to the acyclic objects of the homotopy category. The lemma `exists_forall_apply_eq_zero` gives a bound on the nonzero coordinates of each element of a direct sum indexed by ℕ, so each element belongs to some stage (`ExhaustiveCellData.exists_mem_carrier`). The proof applies the admissible-filtration telescope argument `leftOrthogonal_acyclic_of_admissibleFiltration` to the stage inclusions and coordinate quotients; the bottom stage is isomorphic to the first piece.

The definition `exhaustiveCellDataOfCellCoords` takes the pieces to be direct sums of shifts of the algebra, and `leftOrthogonal_acyclic_of_exhaustiveCellCoords` draws the same conclusion from it. Both still require compatibility of the coordinates with the action, grading, and triangular differential, including the sign (−1)^|sh k i| of the shift on the top coordinate.

The base ring, the algebra and the modules live in one universe. The module docstring also lists a lemma on shifts of left orthogonal modules; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ExhaustiveCellFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.leftOrthogonal_acyclic_shift`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
