# Globalizing normalized blowups at finitely many closed points

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanEquivalencePort`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file treats normalized point blowups away from an open subset as a relation on schemes over the base (`IsNormalizedBlowUpOutside`, with properness over the base added in `IsProperNormalizedBlowUpOutside`), and packages finite sequences using its reflexive transitive closure. For a normal base with finitely many distinguished closed points, `FinitePresentationAwayPointsSituation.exists_properNormalizedBlowUpSequence_of_local` constructs a proper global sequence matching prescribed proper sequences over the spectra of the local rings at those points, when each local sequence blows up only over the closed point. The global sequence is unchanged over the complement of those points. Properness and regularity are checked on the flat cover by the complement and the local spectra (`isProper_of_localizations`, `isRegular_of_localizations`), and `exists_normalizedBlowUpChain_of_reflTransGen` turns a sequence over the normalization of Y into a chain of normalized blowups of Y (Tag 0BGL).

On a normal locally Noetherian scheme of dimension at most two, the local ring at a singular point has dimension exactly two and the point is closed (`ringKrullDim_stalk_eq_two_of_mem_singularLocus`, `isClosed_singleton_of_mem_singularLocus`). For a two-dimensional integral Noetherian scheme with finite normalization and finite singular locus on it, `hasResolutionByNormalizedBlowUps_of_local` proves by this gluing that resolutions by normalized blowups of the spectra of all singular stalks of the normalization give a resolution by normalized blowups of the scheme itself.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/LipmanEquivalencePort.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
