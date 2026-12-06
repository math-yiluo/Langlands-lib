# Kernels of adic evaluation maps

Module `StacksFrontier.RingTheory.AdicCompletion.KerEval`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated ideal I, the kernel of evaluation from the I-adic ring completion into R/Iⁿ is the n-th power of the extended ideal in the completion. The theorem `ker_evalₐ` transfers the kernel computation for module evaluation to the ring evaluation and translates ideal action on the completion into the extended ideal. The module docstring also announces the form with the image of Iⁿ in place of the n-th power; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/KerEval.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AdicCompletion.ker_evalₐ_eq_map_pow`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
