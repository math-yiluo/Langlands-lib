# K-flatness of a projective resolution

Module `StacksFrontier.Homology.TorAmplitude.ProjResKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `M` over a commutative ring `R` in the same universe, `projResComplex_flat_X` shows that every integer-indexed term of the chosen projective resolution complex is flat. The resolution is placed in nonpositive cochain degrees by extending by zero, so each term is projective or zero. `projResComplex_kFlat` applies the criterion for bounded-above complexes of flat modules to obtain K-flatness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/ProjResKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
