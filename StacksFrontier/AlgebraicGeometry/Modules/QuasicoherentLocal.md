# Quasi-coherence from local presentations

Module `StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`presentationOfIso` transports a presentation of a sheaf of modules along an isomorphism. For an open U of X, `presentationOver` uses the equivalence between restriction to the open subscheme and restriction to the site over U, giving a presentation in the latter category. With a cover U_i and a global presentation on each M|_{U_i}, `quasicoherentDataOfPresentation` assembles the data for quasi-coherence, and `isQuasicoherent_of_presentation` gives the property.

`isQuasicoherent_of_restrict` only assumes that the restrictions on the covering opens are quasi-coherent. Refine each open by a cover with presentations; `presentationRestrictImage` transports each resulting presentation of an iterated restriction to a presentation over the corresponding open image in X by the restriction composition and open-image isomorphisms. The combined cover then satisfies the presentation criterion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
