# Complement of the special fibre

Module `StacksFrontier.AlgebraicGeometry.Normalization.ComplementSpecialFiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `q : Y ⟶ Spec A` to the spectrum of a local ring `A`, `complementSpecialFiber q` is the open subscheme `q⁻¹(Spec A ∖ {𝔪_A})`, the inverse image of the punctured spectrum. It is the open complement of the underlying set of the special fibre. The definition needs neither Noetherianity nor normality. The module docstring also announces that this open is normal, for a model of a geometrically normal variety over a discrete valuation ring, after base change to the completion; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/ComplementSpecialFiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SemistableReduction.away_fractionRing_of_dvr`, `AlgebraicGeometry.SemistableReduction.changeFiberIso`, `AlgebraicGeometry.SemistableReduction.complementPullbackIso`, `AlgebraicGeometry.SemistableReduction.isNormal_complementSpecialFiber_baseChange_adicCompletion`, `AlgebraicGeometry.SemistableReduction.opensRange_specMap_away`, `AlgebraicGeometry.SemistableReduction.pullbackCompIso`, `AlgebraicGeometry.SemistableReduction.puncturedSpectrum_eq_basicOpen_of_uniformizer`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
