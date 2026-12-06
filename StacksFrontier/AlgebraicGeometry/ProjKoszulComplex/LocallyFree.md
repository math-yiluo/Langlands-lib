# Generation of the polynomial ring in degree one

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.LocallyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a polynomial ring in n+1 variables over a commutative ring, with the total-degree grading, `adjoin_degree_one_polyGrading` proves that the degree-one piece generates the whole ring as an algebra over its degree-zero piece. This is the generation condition used with standard opens of degree-one elements. The module docstring announces that the terms of the Koszul complex are locally free of rank binom(n+1, j), and Tag 0BQS; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/LocallyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjKoszulComplex.acyclic_koszulComplex_and_locallyFree_koszulTerm`, `Stacks.AlgebraicGeometry.ProjKoszulComplex.exists_coversTop_nonempty_iso_free_koszulTerm`, `Stacks.AlgebraicGeometry.ProjKoszulComplex.hasFiniteBiproducts_over`, `Stacks.AlgebraicGeometry.ProjKoszulComplex.koszulTermOverIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
