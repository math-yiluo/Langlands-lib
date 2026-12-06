# Transporting flatness for module sheaves

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Under the weak sheafification and local-bijection hypotheses on a small ringed site, `IsFlat.of_iso` transports flatness along an isomorphism of module sheaves. Tensoring with isomorphic factors gives naturally isomorphic functors, and the proof uses the exact-functor criterion for flatness. The theorem `IsFlat.of_isZero` treats a zero module sheaf by identifying it with the empty coproduct of flat module sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/FlatTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
