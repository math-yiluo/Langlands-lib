# Eventual properness for a given morphism of image systems

Module `StacksFrontier.AlgebraicGeometry.Limits.ProperImageSystemComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a limit-Noetherian situation with a finally small directed index, let `f : X → Y` be over the limit, with both structural morphisms quasi-separated and of finite type. Let F realize f as a morphism of the image systems of two good diagrams at a stage `i₀`. Assume there are possibly different good diagrams at a common stage and a proper morphism of their models over that stage inducing f.

`eventually_isProper_morphismAt_of_isProper_model` then proves properness of every component of F beyond some `i₃ ≥ i₀`. The proper model first gives a realization with all components proper. Compare the good diagrams by eventual isomorphisms, restrict the two realizations to a common tail, and use naturality to transfer properness through the isomorphisms. `eventually_isProper_morphismAt_of_exists_model` takes existence of the proper model as a single hypothesis. It does not construct that model from properness of f.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystemComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
