# Homogeneous products in two section-ring presentations

Module `StacksFrontier.AlgebraicGeometry.ProjPresentationCompare.HomogeneousProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For either a sheaf graded algebra or a relative Proj `Situation`, over an open `U` the graded ring of sections is a direct sum of homogeneous sections in natural degrees. In the namespaces `SheafGradedAlgebra` and `Stacks.RelativeProj.Situation`, the lemmas `of_mul_of` identify the product of degree-`i` and degree-`j` summands with the product given by the sheaf multiplication placed in degree `i+j`. The lemmas `one_eq` identify the unit with the sheaf unit in degree zero. For `SheafGradedAlgebra`, whose ring structure is constructed, they are `DirectSum.of_mul_of` and `DirectSum.one_def`; a `Situation` selects its structure with `Classical.choice`, so its lemmas also use that structure's `mul_homogeneous` and `one_homogeneous`.

For a quasi-coherent module `E` on `X`, `symSituation` presents the symmetric algebra as a relative Proj situation with base `X`. Given quasi-coherence of the pieces, `situationSheafGradedAlgebra` presents that same algebra as sheaf graded algebra data using the situation's homogeneous pieces. The module docstring also announces two `rfl` equations identifying these with the library's other constructions of `Sym(E)`; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPresentationCompare/HomogeneousProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.situationSheafGradedAlgebra_eq`, `Stacks.SymGraded.symSituation_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
