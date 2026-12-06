# Resolution from an abstract level descent

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.RationalDoublePointResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The spectrum of a two-dimensional normal Nagata local domain defining a rational singularity, with normal domain completion and Gorenstein base, is a rational double point stage (`isRationalDoublePointStage_spec`). The abstract resolution theorem `exists_singularPointBlowupChain_isRegular_of_levels` takes levels on local rings preserved by isomorphisms and completion, with the level element in the maximal ideal. It assumes levels exist unless the next blowup is regular and that each singular point after a blowup satisfies the prescribed lower-level or same-level alternative. The same-level alternative includes a residue-field surjectivity and principal exceptional ideal condition.

These hypotheses yield accessibility of the relevant completion classes and hence a finite sequence of blowups of singular closed points with regular final scheme and all intermediate schemes stages.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/RationalDoublePointResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
