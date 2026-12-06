# Linearity of the determinant in a replacement row

Module `StacksFrontier.LinearAlgebra.Matrix.MaximalMinors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a square matrix `A : Matrix (Fin m) (Fin m) R` over a commutative ring `R` and a row `j`, `det_updateRow_finset_sum` evaluates the determinant after replacing row `j` by a finite sum of rows as the sum of the corresponding determinants: `det(A[j ← ∑_{k ∈ s} w k]) = ∑_{k ∈ s} det(A[j ← w k])`. `det_updateRow_linear` expands it in coordinate rows: `det(A[j ← v]) = ∑_k v k · det(A[j ← e_k])`, where `e_k = Pi.single k 1`.

The first is proved by induction on `s` from additivity of the determinant in the selected row; the second writes `v = ∑_k v k • e_k` and uses the first and homogeneity in that row.

The module docstrings announce the ideal of maximal minors, scalar left inverses of a tall matrix and the product of a tall matrix with the adjugate of its top block (Tags 07DQ and 080R); none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/LinearAlgebra/Matrix/MaximalMinors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 2 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
