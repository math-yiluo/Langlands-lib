# Depth under a surjective algebra map

Module `StacksFrontier.RingTheory.Depth.AlgebraMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a surjective algebra map \(A\to B\), an ideal \(I\subset A\), and a \(B\)-module \(M\) with compatible \(A\)-action, `Module.depth_eq_depth_map_algebraMap` identifies its \(I\)-depth over \(A\) with its \(IB\)-depth over \(B\). Lists from \(I\) act in the same way as their images, preserving each regularity test and length; surjectivity lifts each list in \(IB\) back to \(I\). The top-submodule condition \(IM=M\) also agrees with the corresponding condition over \(B\), so the special case in the depth definition is preserved.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/AlgebraMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
