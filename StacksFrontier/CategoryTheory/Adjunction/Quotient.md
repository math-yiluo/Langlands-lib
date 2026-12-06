# Adjunctions on quotient categories

Module `StacksFrontier.CategoryTheory.Adjunction.Quotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the left and right functors of an adjunction send the respective generating relations to equal maps in the quotients, both functors descend to their canonical lifts and remain adjoint (`adjunctionLift`). The descended unit and counit are obtained by mapping the original components to the quotients. Naturality follows from naturality before quotienting, and the triangle identities are the images of the original identities.

The second construction, `adjunctionOfSquares`, allows given functors between the quotients with comparison squares commuting up to natural isomorphism. These squares imply the relation conditions for canonical descent. Transporting the resulting adjunction along the comparisons yields the asserted adjunction; no extra compatibility between the two comparison isomorphisms is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Adjunction/Quotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
