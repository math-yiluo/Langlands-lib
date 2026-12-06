# A sheaf of modules with empty support is zero

Module `StacksFrontier.AlgebraicGeometry.DevissageNoetherian.EmptySupportVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules F on a topological space, `isZero_of_supp_eq_empty` says that empty support makes F a zero object. Each stalk is a subsingleton, so any two sections of the same open have equal germs and are equal by the sheaf condition. The identity map is therefore zero. No Noetherianity or quasi-coherence is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DevissageNoetherian/EmptySupportVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
