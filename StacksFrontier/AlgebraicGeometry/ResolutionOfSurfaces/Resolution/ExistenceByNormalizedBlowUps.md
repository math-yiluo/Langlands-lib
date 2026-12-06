# Converting normalized blowup sequences to chains

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.ExistenceByNormalizedBlowUps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A sequence of normalized blowups starts at the original scheme, while the chain in a normalized-blowup resolution starts at its normalization. Over a normal Nagata base, a normalized sequence therefore gives such a chain (Tag 0BGL), with endpoint isomorphic to the sequence's over the base (`exists_normalizedBlowUpChain_of_normalizedBlowUpSeq`). The construction transports individual normalized blowups at closed points along isomorphisms of the blown-up scheme (`exists_normalizedBlowUpScheme_iso_of_iso`). Over such a base, if the sequence ends in a regular scheme, the base has a resolution by normalized blowups (`hasResolutionByNormalizedBlowUps_of_normalizedBlowUpSeq`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/ExistenceByNormalizedBlowUps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
