# Checking coherence of a higher direct image on base opens

Module `StacksFrontier.AlgebraicGeometry.ProjectiveCoherentImage.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isCoherent_restrict_higherDirectImage` transports coherence of the p-th higher direct image along a restricted scheme morphism f|ᵥ to coherence of the restriction to V of the p-th higher direct image along f. This uses the open-restriction isomorphism and invariance of coherence under isomorphism.

`isCoherent_higherDirectImage_of_cover` applies these comparisons to a cover of the base. It requires coherence of the restricted direct image on every member and an explicit `hglue` hypothesis: coherence of module sheaves on members of an open-subscheme cover implies coherence on the whole scheme. This is the locality step of Tag 02O4, not a proof of that gluing hypothesis or of projective direct-image finiteness.

The module docstring also announces the same step for an open cover of the base given as a scheme cover, and the whole reduction with the projectivity predicate as a parameter; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveCoherentImage/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveCoherentImage.isCoherent_higherDirectImage_of_locallyProjective`, `AlgebraicGeometry.ProjectiveCoherentImage.isCoherent_higherDirectImage_of_openCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
