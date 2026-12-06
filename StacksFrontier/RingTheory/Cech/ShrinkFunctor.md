# Functoriality of the small alternating Čech complex

Module `StacksFrontier.RingTheory.Cech.ShrinkFunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring and f : Fin r → R. An R-linear map g : M → N induces maps `Cech.cechModMap` on the localized modules making up the alternating Čech terms and `Cech.cechTermMap` on the terms, with M, N and R in independent universes; they respect identities and composition. These maps commute with further localization (`Cech.cechι_comp_cechModMap`), so their direct sums commute with the differential (`Cech.cechTermMap_comp_cechD`). Conjugating by the term equivalences of the small model gives `Cech.cechTermShrinkMap` with the same compatibility and composition law there. This yields the functor `cechFunctorShrink` from `ModuleCat.{v} R` into natural-number-indexed cochain complexes of `ModuleCat.{v} R`, sending M to `Cech.cechComplexShrink f M`, and `extendedCechFunctorShrink` after extension by zero to integer degrees. The module universe of the small model can be independent of the ring universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Cech/ShrinkFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 28 are kept. The 1 left out are not needed by the results for which the extract is made: `Cech.cechModMap_mk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
