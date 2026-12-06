# Exact restriction along an open immersion

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion of schemes `f`, restriction of module sheaves `restrictFunctor f` is additive (instance `restrictFunctor_additive`) and preserves finite limits (instance `restrictFunctor_preservesFiniteLimits`). Additivity follows from preserving binary coproducts and hence binary biproducts. Finite limits can be checked after forgetting to the underlying presheaves of additive groups, where restriction is precomposition by `f.opensFunctor.op`; the forgetful functor reflects them. The module docstring deduces exactness from these and the preservation of colimits by restriction, a left adjoint, citing Stacks Tag 0A86; exactness itself is not stated in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
