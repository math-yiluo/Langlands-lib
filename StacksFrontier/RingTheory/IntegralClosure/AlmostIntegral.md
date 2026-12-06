# The induced algebra structure on polynomial rings

Module `StacksFrontier.RingTheory.IntegralClosure.AlmostIntegral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`polynomialAlgebra` (instance): for commutative rings R and K with an R-algebra structure on K, the `R[X]`-algebra structure on `K[X]` induced by it, which is `Polynomial.algebra R K`.

The module docstring announces almost integral elements and completely normal domains; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/IntegralClosure/AlmostIntegral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `IsCompletelyNormal`, `isAlmostIntegral_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
