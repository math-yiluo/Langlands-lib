# Ideal-power quotients and functions on closed subschemes

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerQuotientSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf `J` on `Z`, let `iₙ : Zₙ = V(Jⁿ) ↪ Z`. The isomorphism `idealPowerQuotientSubschemeIso` identifies `𝒪_Z/Jⁿ` with `(iₙ)_* 𝒪_{Zₙ}` by identifying the quotient with the pushforward of the pullback and then identifying the pulled-back unit. On global sections the quotient projection is restriction along `iₙ` (`idealPowerQuotientSubschemeSectionsIso_hom_app_top_π`).

For `n ≤ m`, `idealPowerQuotientSubschemeIso_naturality` identifies the quotient transition with the map of pushforwards induced by `Zₙ ↪ Zₘ`. Equality is checked after precomposing with the epimorphic cokernel projection, using compatibility of the unit maps with composition. On global sections the transition is the pullback of functions along that inclusion (`idealPowerQuotientSubschemeSectionsIso_hom_app_top_drop`). Separately, `moduleGlobalSectionsRightDerivedZeroIso` identifies the zeroth right derived functor of global sections with global sections itself. The isomorphism of global-section modules as a separate definition, and its specialization to the ideal sheaf of an ideal of an affine base, both announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerQuotientSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 13 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSectionsIso`, `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSectionsIso_hom_app_top_drop`, `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSectionsIso_hom_app_top_π`, `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSubschemeSectionsIso`, `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSubschemeSectionsIso_hom`, `Stacks.Cohomology.FormalFunctions.idealPowerQuotientSubschemeSectionsIso_hom_apply`, `Stacks.Cohomology.FormalFunctions.idealPowerSubschemeIsoPullback`, `Stacks.Cohomology.FormalFunctions.map_idealPowerQuotientDrop_comp_idealPowerQuotientSubschemeSectionsIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
