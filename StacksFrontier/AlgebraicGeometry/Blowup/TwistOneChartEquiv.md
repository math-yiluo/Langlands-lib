# Local isomorphism of the first twist and exceptional ideal

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneChartEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a standard blowup chart from a section `a` of the centre ideal on an affine base open. On opens `V` contained in this chart, `chartTwistSections` reads a section of the first twist on the corresponding open of the local Rees Proj. Dividing by its degree-one trivializing section yields `chartTwistCoeff`, a function on `V`. The map is additive, linear, bijective and compatible with restriction, giving `chartTwistEquiv`.

The exceptional ideal, viewed as the sheaf of modules `exceptionalIdealModule`, is principal on the chart with a regular generator, namely the pullback of `a` from the base; `chartGeneratorRes_eq_appLE` writes its restriction to `V` as that pullback. `chartIdealEquiv` identifies sections of the ideal over `V` with functions on `V`; its inverse multiplies by this generator. Composing gives `chartEquiv`, the local linear equivalence from sections of `𝒪(1)` to sections of the exceptional ideal module. `incl_app_chartEquiv` identifies its image in the structure sheaf with the coefficient times the restricted generator. Injectivity of the inclusion then allows the restriction compatibility `chartEquiv_map` to be checked in the structure sheaf. This constructs the comparison on a fixed chart, not its gluing across the blowup.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneChartEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
