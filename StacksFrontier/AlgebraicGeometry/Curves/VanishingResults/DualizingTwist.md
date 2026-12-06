# A triviality test for an invertible sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Cohen–Macaulay curve situation the ring of global functions is the base field, so `isUnit_of_ne_zero` makes every nonzero global function a unit. If a global section of an invertible sheaf `L` and a global section of its inverse have nonzero product, their product is therefore a unit. The theorem `isTrivial_of_globalSectionsMulNegOne_ne_zero` deduces that `L` is trivial.

The predicate `DualityVanishing` records, for a candidate sheaf `ω`, the assertion that absence of global sections of an invertible sheaf's inverse implies vanishing of `H¹(X,ω ⊗ L)`. It is a definition here, not a proof of this assertion for the dualizing sheaf. The global-generation step and the vanishing of `H⁰(X, L^{⊗−1})` announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.subsingleton_globalSections_inverse`, `AlgebraicGeometry.GlobalGenerationPairsNontrivially`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
