# Identity and composition for adic completion maps

Module `StacksFrontier.RingTheory.Rig.AdicCompletionMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A ring map f:R→S with f(I)S⊆J induces a map between the I-adic and J-adic completions. If g:S→T likewise takes J into K, `adicCompletionMap_comp` identifies the composite completion map with that for g∘f. The theorem takes all three ideal-containment witnesses as arguments. By `adicCompletionMap_id`, the map for the identity on R with the same ideal on both sides is the identity. Both proofs compare all finite quotient coordinates, where the equalities reduce to functoriality of quotient maps.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Rig/AdicCompletionMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
