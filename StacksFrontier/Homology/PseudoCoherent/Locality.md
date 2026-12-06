# Derived localization and descent on principal opens

Module `StacksFrontier.Homology.PseudoCoherent.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`localizationAwayFunctorAux` extends scalars along \(R\to R_f\), for a commutative ring \(R\). Flatness gives an exact termwise functor and `localizationAway_isTriangulated`. `localizationAwayHomologyIso` computes \(H^n(K_f)\) as \(H^n(K)_f\) using the exact-functor homology comparison `mapDerivedCategoryCompHomologyFunctorIso`.

For a finite family of elements generating the unit ideal, `isPseudoCoherentFrom_of_localization` descends \(m\)-pseudo-coherence from the principal localizations. Local cohomological upper bounds yield a common global bound because vanishing is detected on the cover. At the top nonzero degree, finite generation descends, and a finite free module placed there maps onto the cohomology. Taking the cone lowers the upper bound; the local pseudo-coherence hypotheses propagate through the triangles, allowing induction down to \(m\). `isPseudoCoherentFrom_and_isPseudoCoherent_of_localizationAux` combines this with the all-degree criterion for full pseudo-coherence. The localization of a bounded finite free approximation is again of that form.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/PseudoCoherent/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
