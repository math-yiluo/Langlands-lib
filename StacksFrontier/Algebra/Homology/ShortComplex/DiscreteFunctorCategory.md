# Componentwise exactness of a short complex of functors

Module `StacksFrontier.Algebra.Homology.ShortComplex.DiscreteFunctorCategory`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an abelian category `D` and any type `α`, `exact_of_app_discrete` proves a short complex `S` in `Discrete α ⥤ D` exact if its evaluation at every index is exact. Evaluation preserves homology, so every value of the homology of `S`, itself a functor, is zero. A functor whose values are all zero is a zero object, so `S` is exact. No finiteness or smallness is assumed on `α`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ShortComplex/DiscreteFunctorCategory.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
