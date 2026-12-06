# Monoidal functors under transport of tensors

Module `StacksFrontier.CategoryTheory.Monoidal.ReseatFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.MonoidalCategory.reseatMonoidalInverse e ε` makes the identity functor monoidal from the given structure on C to `reseat e ε`, by inverting `reseatMonoidal` with `Equivalence.inverseMonoidal`. For `e : curriedTensor C ≅ T`, `ε : 𝟙_ C ≅ U`, `e' : curriedTensor D ≅ T'` and `ε' : 𝟙_ D ≅ U'`, `Functor.monoidalReseat` makes a monoidal functor `F : C ⥤ D` monoidal from `reseat e ε` to `reseat e' ε'`. It is the composite of the identity, monoidal from the re-seated source to the given one, then F, then the identity, monoidal from the given target to its re-seating.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Monoidal/ReseatFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
