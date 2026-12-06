# Transport of exact pairings across tensor comparisons

Module `StacksFrontier.CategoryTheory.Monoidal.ReseatExactPairing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `e : curriedTensor C ≅ T` and `ε : 𝟙_ C ≅ U`, `CategoryTheory.MonoidalCategory.reseatMonoidalSymm e ε` makes the identity functor monoidal from the original structure on C to `reseat e ε`, by inverting `reseatMonoidal` with `Equivalence.inverseMonoidal`. `exactPairingReseat` transfers an exact pairing of X and Y to `reseat e ε`, and `exactPairingOfReseat` transfers one back. Both are the library's `ExactPairing.stacksMap` along the identity functor, made monoidal in the corresponding direction.

The module docstring also announces the transport of an exact pairing between two re-seats of one structure along one unit isomorphism; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/ReseatExactPairing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.MonoidalCategory.exactPairingReseatOfReseat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
