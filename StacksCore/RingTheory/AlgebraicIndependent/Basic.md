# Algebraically independent sets

Module `StacksCore.RingTheory.AlgebraicIndependent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R`, `A` and `B` be commutative rings with `R`-algebra structures on `A` and `B`. If `s ⊆ A` is algebraically independent over `R` and `f : A →ₐ[R] B` is injective, `AlgebraicIndepOn.image` shows that `f(s)` is algebraically independent over `R`. The proof maps the inclusion family indexed by `s` along `f` and passes to its image set.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksCore/RingTheory/AlgebraicIndependent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `algebraicIndependent_subtypeVal_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
