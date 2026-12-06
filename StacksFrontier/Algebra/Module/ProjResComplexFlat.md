# K-flatness of a chosen projective resolution

Module `StacksFrontier.Algebra.Module.ProjResComplexFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring, `projResComplex_isStrictlyLE` shows that the chosen projective resolution, read as an integer cochain complex, has zero terms above zero. `projResComplex_projective` gives projectivity of every term, including the zero terms outside the original resolution. `projResComplex_kFlat` applies the K-flatness criterion for a strictly bounded above complex of projectives; K-flatness is the library's predicate `StacksKFlat`. The assertion concerns the chosen cochain model of the projective resolution. The module docstring also announces termwise flatness, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/ProjResComplexFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.FaithfullyFlat.projResComplex_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
