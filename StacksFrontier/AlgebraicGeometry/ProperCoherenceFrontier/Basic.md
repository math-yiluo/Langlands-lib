# Reducing proper direct-image coherence to integral ideal sheaves

Module `StacksFrontier.AlgebraicGeometry.ProperCoherenceFrontier.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume the higher direct images of pushforwards of quasi-coherent ideal sheaves from integral closed subschemes are coherent in the setting packaged by `HigherDirectImageIsCoherentOnIntegralIdeals`. Then `higherDirectImageIsCoherentOverAffineBase_of_integralIdeals` proves coherence of higher direct images of every coherent module for a proper morphism to an affine locally Noetherian scheme. The source is Noetherian and coherent dévissage reduces to the stated integral-ideal case; exact sequences give the closure steps.

`higherDirectImageIsCoherent_of_integralIdeals` extends the conclusion to a locally Noetherian base by the affine-cover criterion. `moduleFinite_cohomology_of_integralIdeals` uses the equivalence over an affine base between direct-image coherence and finiteness of the cohomology module over the base section ring. These implications toward Tags 02O5 and 02O6 leave the integral-ideal assertion as an explicit input. The module docstring also announces that each tag is equivalent to the integral-ideal statement; only the implications above are in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherenceFrontier/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProperCoherenceFrontier.forall_moduleFinite_cohomology_iff_integralIdeals`, `AlgebraicGeometry.ProperCoherenceFrontier.higherDirectImageIsCoherentOverAffineBase_iff_integralIdeals`, `AlgebraicGeometry.ProperCoherenceFrontier.higherDirectImageIsCoherent_iff_integralIdeals`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
