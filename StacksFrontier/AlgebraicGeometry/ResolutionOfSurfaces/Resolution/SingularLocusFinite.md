# Finiteness of the singular locus of a normal surface

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.SingularLocusFinite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A normal Noetherian scheme of dimension at most two that is J-2 has a finite singular locus (`AlgebraicGeometry.finite_singularLocus_of_isJ2`). Its regular locus is open by the J-2 condition. Normality gives regularity in codimension at most one, so every singular point has a two-dimensional local ring and is closed. A closed subset consisting entirely of closed points is finite in the Noetherian scheme.

`AlgebraicGeometry.finite_singularLocus_of_locallyOfFiniteType_over_completeLocalRing` gives this finiteness for a normal Noetherian scheme of dimension at most two locally of finite type over a Noetherian local ring precomplete at its maximal ideal, using the J-2 theorem for that base (Tag 07R5).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/SingularLocusFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
