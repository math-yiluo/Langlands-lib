# Vanishing of pushforward off the image

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If an open in the target of a ringed-space morphism has empty inverse image, the restriction of any pushed-forward module sheaf to that open is zero (`isZero_restrictModules_pushforward_of_preimage_eq_bot`). Its sections over an open W of U are sections over i⁻¹W, an empty open of the source, hence trivial (`subsingleton_sections_of_eq_bot`, `isZero_of_subsingleton_sections`). Degree by degree this gives `isZero_restrictComplex_pushforward_of_preimage_eq_bot` for a pushed-forward complex.

For a closed embedding the derived pushforward is induced by exact degreewise pushforward. The theorem `isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot` therefore gives the same vanishing after derived restriction to the open.

The module docstring also announces that a zero object is approximated by the zero complex in every degree and the resulting approximation clause at a point outside the closed image; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_local_approximation_derivedPushforward_of_notMem_range`, `AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_of_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
