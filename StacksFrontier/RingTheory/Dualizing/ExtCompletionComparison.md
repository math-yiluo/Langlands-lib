# Ext as cohomology of derived Hom

Module `StacksFrontier.RingTheory.Dualizing.ExtCompletionComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.extDerivedHomLinearEquiv`: for a commutative ring `A`, objects `K` and `ω` of the derived category of `ModuleCat.{max u v} A`, and `i : ℤ`, an `A`-linear equivalence between morphisms `K ⟶ ω[i]` and the degree-`i` cohomology of `RHom_A(K, ω)` (`dualizingDerivedHomFunctor`).

It is the component at `K` of the natural isomorphism `StacksDraft.DerivedHom.ExtComparison.extCohomologyComparisonIso`, with the universe lift removed. No hypothesis on `K` or `ω` is needed.

The module title and docstring also announce finiteness of `Ext^i_A(K, ω)` for a dualizing `ω` and a comparison of adic completions; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/ExtCompletionComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.adicCompletionExtLinearEquiv`, `Dualizing.finite_ext_of_isDualizingComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
