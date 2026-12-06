# Strict perfection under stupid truncation

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedBelowApproximation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isStrictlyPerfect_stupidTrunc` shows that stupid truncation of a strictly perfect cochain complex of 𝒪_X-modules, X a ringed space, along any embedding of a complex shape into the cochain shape on ℤ with `IsRelIff` is strictly perfect. Every term of the truncated complex is either zero or isomorphic to an original term. Thus the complex remains bounded, and each term remains a direct summand of a finite free module sheaf.

The module docstring also announces the upgrade of the local strictly perfect approximation of an m-pseudo-coherent complex to one with no terms below degree m; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedBelowApproximation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_isZero_X_below_approximation`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
