# Cohomological bounds and pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedAbove`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A complex with zero cohomology in every degree at least m is m-pseudo-coherent (`isPseudoCoherentComplexFrom_of_isZero_homology_ge`), and the corresponding derived object statement is `isPseudoCoherentFrom_of_isZero_homology_ge`. The zero complex provides the local approximation in the defining range.

Conversely, `exists_isZero_homology_gt_derivedRestrict` shows that an m-pseudo-coherent derived object has cohomology bounded above on some open neighbourhood of each point. Indeed a strictly perfect approximating complex is bounded above and agrees with it on higher cohomology.

Exact restriction preserves cohomology vanishing, and every open in an inducing subspace is the inverse image of an ambient open. `isZero_homology_derivedPushforward` also shows that a closed embedding preserves the cohomology vanishing of an object in any specified degree, by exactness of pushforward. These are vanishing and bound lemmas, not a general relative pseudo-coherence comparison.

The module docstring also announces boundedness above on neighbourhoods of the form i⁻¹U and m-pseudo-coherence of Ri_*E for E without cohomology in degrees at least m; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedAbove.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_opens_isZero_homology_gt_derivedRestrict_preimage`, `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedPushforward_of_isZero_homology_ge`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
