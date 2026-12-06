# Modifications over punctured spectra in dimension at most two

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.PuncturedSpectrumModification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_morphismRestrict_of_isModification`: a modification over a Noetherian normal local domain of dimension at most two is an isomorphism over any open avoiding the closed point. All stalks on such an open have dimension at most one (`ringKrullDim_stalk_le_one_of_ne_closedPoint`). There the modification is finite, and a finite birational morphism to a normal integral scheme is an isomorphism.

For a closed point of a locally Noetherian normal scheme with local ring of dimension at most two, this proves the punctured-open isomorphism for modifications of its local spectrum (`isIso_pullback_puncturedOpen_of_isModification`, stated for a closed point whose local ring is a Noetherian normal domain of dimension at most two). Properness and the Noetherian assumption also give finite presentation, yielding `ModificationIsFinitePresentationAway` (`modificationIsFinitePresentationAway_of_isLocallyNoetherian`). `normalModificationIsIsoAwayFromClosedPoint` proves `NormalModificationIsIsoAwayFromClosedPoint A` for a Noetherian domain `A` of dimension at most two: for a normal modification over it, the dimension bound needed to apply this punctured-spectrum argument at each closed point follows from proper birationality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/PuncturedSpectrumModification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
