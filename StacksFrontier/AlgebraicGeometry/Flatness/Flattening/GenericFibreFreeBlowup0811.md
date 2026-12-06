# A generic-fibre freeness input for flattening

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.GenericFibreFreeBlowup0811`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.finitePresentationHasGenericFibreFreeBlowup` gives the generic-fibre freeness blowup for a quasi-compact quasi-separated base, an affine, flat, finitely presented morphism f with geometrically integral fibres, and a quasi-coherent finite-type module whose pullback over a quasi-compact open W is finitely presented and flat over W. It returns a finitely presented centre avoiding W and an open above the blowup surjecting onto it, on which the strict transform has local finite-rank trivializations. The proof applies `exists_isAdmissibleBlowup_opens_finitelyLocallyFree_surjective` (Stacks Tag 0811), whose hypothesis of flatness at the generic points of the fibres over W follows from flatness over W. Finite presentation passes between the restriction and the pullback to f⁻¹W by `restrictFunctorIsoPullback`, the trivializations, given for the restriction of the strict transform to an open, are carried to its `over` form on that open by `overIsoOfRestrictIso`, and the admissibility of the blowup is discarded.

The affine-chart and morphism forms of the flatness assertion of Tag 0815, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/GenericFibreFreeBlowup0811.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.AffineChartFlatteningCentreUnderSourceHypotheses.of_compactSpace`, `AlgebraicGeometry.finitePresentationHasAffineChartFlatteningCentre`, `AlgebraicGeometry.finitePresentationHasFlatteningBlowup`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
