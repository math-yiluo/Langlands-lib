# The inductive steps for resolving complete local surfaces

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteLocalSteps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file assembles the degree induction for Tag 0BGN over a two-dimensional regular complete local subring; its inputs are hypotheses of the theorems. In the base case with no intermediate field other than the ends, `isReductionToRationalSingularitiesPossible_of_forall_eq_bot_or_eq_top` deduces that reduction to rational singularities is possible (a uniform cohomology bound) from the supplied regular local rationality (`reg`, Tag 0B4Q) and the supplied separable (`sep`, Tag 0AXL) or prime-degree purely inseparable (`insep`, Tag 0B4U) ascent, the extension being one or the other. `exists_isResolution_of_isReductionToRationalSingularitiesPossible` then takes a supplied normal modification with rational singularities at its closed points (`seq`), whose singular points are finitely many and closed, and resolves them by a supplied local input (`rat`) and globalization.

In the intermediate-field case, `exists_isResolution_of_completeCaseStep` takes a supplied geometric construction (`geo`) giving a normal modification with finitely many singularities whose completed stalks are finite over regular complete local rings of dimension two with rank at most [A : B]. The induction hypothesis resolves these completions, and the supplied complete case of Tag 0BGM (`complete`) gives normalized blowups, which descend to the stalks and globalize. The final theorem `exists_isResolution_of_isAdicComplete_of_inputs` proves Tag 0BGN for a Noetherian complete local normal domain of dimension two from `complete`, `reg`, `sep`, `insep` and `rat`, supplying `geo` and `seq` from other files.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteLocalSteps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
