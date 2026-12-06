# Restrictions of structure rings on standard Proj opens

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjStructureRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For homogeneous f,g of positive degrees in a nonnegatively graded commutative ring with D₊(g) contained in D₊(f), `basicOpenIsoAway_restrict` identifies restriction of functions with the canonical map `degreeZeroRingMap` A₍f₎ → A₍g₎ of degree-zero localization rings: Mathlib's chart identifications `Proj.basicOpenIsoAway` intertwine the maps. To verify the equality, evaluate at each homogeneous prime of D₊(g); the private `val_mapId` turns both sides into maps of ordinary localizations induced by the identity of the ring, and two ring maps out of the localization at f that agree on the ring are equal. The containment is a hypothesis. The corresponding square of affine charts of schemes and the comparison of their open ranges, announced by the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjStructureRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `ProjectiveSpectrum.SpecMap_degreeZeroRingMap_awayι`, `ProjectiveSpectrum.awayToSection_restrict`, `ProjectiveSpectrum.basicOpenToSpec_SpecMap_degreeZeroRingMap`, `ProjectiveSpectrum.basicOpenToSpec_SpecMap_degreeZeroRingMap_assoc`, `ProjectiveSpectrum.opensRange_awayι_le`, `ProjectiveSpectrum.projBasicOpen_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
