# Gorensteinness under a flat local map

Module `StacksFrontier.RingTheory.Dualizing.FlatLocalGorenstein`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.isGorensteinLocalRing_iff_of_flat` (Tag 0BJL): let `A → B` be a flat local homomorphism of Noetherian local rings (possibly in different universes), and `I = 𝔪_A B`. Then `B` is Gorenstein if and only if `A` and the closed fibre `B ⧸ I` are Gorenstein.
- `Dualizing.isGorensteinLocalRing_of_ringEquiv`: a Noetherian local ring isomorphic to a Gorenstein local ring is Gorenstein; it is the case of a ring isomorphism, which is flat and local.

The proof uses the criterion that a Noetherian local ring is Gorenstein if and only if `Ext^i` of its residue field into the ring vanishes for large `i`, transported to a common module universe. The map is faithfully flat, being flat and local; flat base change of these Ext groups shows that `B` Gorenstein implies `A` Gorenstein (private `isGorensteinLocalRing_of_faithfullyFlat`). When `A` is Gorenstein, derived Hom along `B → B ⧸ I` of `B` is `B ⧸ I` placed in a single degree `d` (`derivedHom_closedFibre_iso_single`); the adjunction between restriction of scalars and derived Hom then identifies the Ext groups of the residue field into `B` with those into `B ⧸ I`, shifted by `d`, so the two rings are Gorenstein together (`isGorensteinLocalRing_iff_quotient_of_derivedHom_iso_single`). The derived categories are taken at the standard model.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BJL](https://stacks.math.columbia.edu/tag/0BJL) | `isGorensteinLocalRing_iff_of_flat` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/FlatLocalGorenstein.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
