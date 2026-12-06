# Germs of linear-system sections modulo the square of the maximal ideal

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneralPosition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Bertini family D, a point x of X and an element v of the linear system V, `notMem_maximalSqSmul_iff_evalVector_ne_zero` says that the germ of the section assigned to v lies outside `𝔪_x²L_x` exactly when its evaluation in `L_x/𝔪_x²L_x` is nonzero. The evaluation is the quotient class of the germ, and that class is zero exactly for elements of the defining submodule. No closedness, smoothness or dimension hypothesis is used. The module docstring describes the general-position open and the general smooth member in general position; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGeneralPosition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 1 are kept. The 11 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
