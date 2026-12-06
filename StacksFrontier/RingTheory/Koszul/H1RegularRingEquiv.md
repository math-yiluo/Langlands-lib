# H₁-regularity under ring isomorphisms

Module `StacksFrontier.RingTheory.Koszul.H1RegularRingEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isH1Regular_map_ringEquiv` transports H₁-regularity of a finite sequence across a ring isomorphism. A relation on the image is pulled back to the original ring, expressed by elementary Koszul relations there, and then sent forward.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/H1RegularRingEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
