# Generation in degree one for a sheaf graded algebra

Module `StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf graded algebra A on a scheme S, `IsGeneratedInDegreeOne` requires that, on every affine open U, the degree-one submodule of its graded section ring generate that ring as an algebra over its degree-zero part. The condition is a definition expressed by equality of the algebraic span with the whole ring via `Algebra.adjoin`. The module docstring announces the functor of invertible degree-one quotients of Tag 01O4 and results on strict isomorphism of its pairs; none of these is in the file, which also proves no representability result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 1 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
