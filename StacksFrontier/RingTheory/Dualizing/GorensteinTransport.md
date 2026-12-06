# Invariance of Gorensteinness under ring isomorphisms

Module `StacksFrontier.RingTheory.Dualizing.GorensteinTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isGorensteinLocalRing_ringEquiv_iff` says that isomorphic Noetherian local rings are Gorenstein together. It transports the local property along a ring isomorphism and then along its inverse, each step being `Dualizing.isGorensteinLocalRing_of_ringEquiv`, the flat local criterion (Tag 0BJL) applied to an isomorphism. Both rings lie in the same universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/GorensteinTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
