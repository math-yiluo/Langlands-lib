# Smoothness at minimal primes of a geometrically reduced algebra

Module `StacksFrontier.RingTheory.GeometricallyReduced.SmoothLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All rings lie in one universe; `Algebra.IsGeometricallyReduced` is Mathlib's notion.

- `Algebra.isReduced_tensorProduct_localization`: for `k`-algebras `B`, `L` and a submonoid `M` of `B`, if `L ⊗[k] B` is reduced then so is `L ⊗[k] Localization M`, which is a localization of it.
- `Algebra.isGeometricallyReduced_localization`: over a field `k`, a localization of a geometrically reduced `k`-algebra is geometrically reduced (apply the previous result with `L` an algebraic closure of `k`).
- `Algebra.isSmoothAt_of_mem_minimalPrimes`: a geometrically reduced algebra `B` over a field `k` is smooth at every minimal prime `q`. The ring `B_q` is reduced of dimension zero, hence a field; it is geometrically reduced, hence a separable extension of `k`, hence formally smooth over `k`.
- `Algebra.mem_smoothLocus_of_mem_minimalPrimes`: the same as membership of `Algebra.smoothLocus k B`.

Smoothness at a prime is Mathlib's `Algebra.IsSmoothAt`, formal smoothness of the localization; no finiteness hypothesis on `B` is made. The module docstring also lists `Algebra.eq_zero_of_forall_exists_notMem_smoothLocus`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyReduced/SmoothLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Algebra.eq_zero_of_forall_exists_notMem_smoothLocus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
