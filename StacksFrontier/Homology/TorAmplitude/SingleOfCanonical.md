# From canonical Tor amplitude to resolution tests in degree zero

Module `StacksFrontier.Homology.TorAmplitude.SingleOfCanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `M` over a commutative ring `R`, `hasTorAmplitude0DJF_single_of_canonical` transfers any amplitude `[a, b]` of `M[0]` for the canonical derived tensor product to the projective-resolution test (Tag 0DJF) for the single-term cochain complex; modules lie in the universe of `R`. Transfer the derived amplitude first to the chosen projective resolution of `M`, which is bounded above, termwise flat and K-flat. The equivalence of tests applies there. Tensoring its augmentation with the K-flat projective resolution of each test module preserves the quasi-isomorphism, giving the required vanishing on the single-term complex.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/SingleOfCanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
