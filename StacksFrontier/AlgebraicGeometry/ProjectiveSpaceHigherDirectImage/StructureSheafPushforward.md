# Pushforward of the structure sheaf of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.StructureSheafPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the structure morphism of projective n-space over any scheme S, the map of sheaves of rings from the structure sheaf of S to the pushforward of the structure sheaf is an isomorphism (`isIso_c_structureMorphism_projectiveSpaceOver`), by the section calculation on an affine basis. The same holds for the canonical map of module sheaves (`isIso_unitToPushforwardUnit_projectiveSpaceOver`), yielding `pushforwardUnitIso`.

`pushZeroTwistIso` gives the corresponding degree-zero right derived pushforward of the zeroth twist in positive dimension, using the degree-zero comparison with underived pushforward and the identification of 𝒪(0) with the unit sheaf.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XI 1.1 | `pushZeroTwistIso` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/StructureSheafPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
