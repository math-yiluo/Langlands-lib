# Coherence in long exact sequences of higher direct images

Module `StacksFrontier.AlgebraicGeometry.ProperCoherentImage.Devissage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isCoherent_of_exact₄` gives coherence of the middle term of a five-term sequence exact at the three interior terms if the other four terms are coherent. The argument uses that coherent modules form a weak Serre class (Stacks, Tag 02MO). For any morphism of schemes f, `higherDirectImageDeltaFunctor f` organizes the higher direct images Rᵖf_* (via `Functor.rightDerivedPlus`, p ≥ 0) into a cohomological δ-functor. By `isCoherent_higherDirectImage_terminal`, every higher direct image of the terminal (zero) module is coherent. `isCoherent_higherDirectImage_X₂_of_shortExact` applies the five-term criterion to the long exact sequence when the outer modules have coherent higher direct images in every degree, using injectivity at degree zero for the initial exact segment.

`isNoetherian_of_isProper_of_isAffine` gives a Noetherian source for a proper morphism to an affine locally Noetherian scheme: finite type gives local Noetherianness, and quasi-compactness gives the global condition. `HigherDirectImageIsCoherentOnIntegralIdeals` asks for coherence on direct images of quasi-coherent ideals from integral closed subschemes in this setting. `higherDirectImageIsCoherentOnIntegralIdeals_of_overAffineBase` deduces this restricted property from coherence for all coherent modules over affine bases, using coherence of the closed-immersion direct image of the ideal. The module docstring also announces the dévissage reduction from the integral-ideal case to all coherent modules and the resulting equivalence; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherentImage/Devissage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProperCoherentImage.higherDirectImageDeltaFunctor_functor`, `AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherentOnIntegralIdeals_iff_overAffineBase`, `AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherentOverAffineBase_of_integralIdeals`, `AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherent_of_integralIdeals`, `AlgebraicGeometry.ProperCoherentImage.isCoherent_higherDirectImage_of_integralIdeals`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
