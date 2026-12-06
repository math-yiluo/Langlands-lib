# Pointwise bijectivity of a blowup off its centre

Module `StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Bijective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the blowup of ideal sheaf data `I` on a scheme `X`, `exists_blowUpToBase_eq_of_notMem_support` gives a point above each point outside the support of `I`. `blowUpToBase_injective_of_notMem_support` says that two points with the same image outside that support coincide. The restricted blowup is an isomorphism over the complement, hence its underlying map is bijective; the statements transfer this to points of the full schemes. No bijectivity is claimed on the centre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/IsomorphismOffCenter/Bijective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
