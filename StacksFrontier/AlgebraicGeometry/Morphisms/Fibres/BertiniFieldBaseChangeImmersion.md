# Immersive linear systems after extending the base field

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an extension `K/k` and a basis of the linear system V indexed by `Fin (m + 1)`, the sections of the base-changed basis are the pullbacks of the original ones (`Stacks.Bertini.FamilyDivisors.sectionOf_baseChangeFamily_comp_baseChange`). If the original basis generates and gives an immersion and the base-changed basis generates, then the new map to projective space is immersive (`isImmersive_baseChangeFamily`). It is the base change of the original projective-space morphism.

For a smooth original scheme, a generating linear system and an immersive basis, `forGeneral_smooth_specializedDivisor_baseChangeAlgebraicClosure` proves smoothness of the specialized divisors for general parameters after base change to `k̄`. Generation, smoothness and the immersion transfer, giving the algebraically closed case. General parameters means a single nonempty open of the new parameter space, with the property at its points over every further field extension. This does not descend the conclusion to k.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniFieldBaseChangeImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
