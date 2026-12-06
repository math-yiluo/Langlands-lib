# A flat ring map preserves nonzerodivisors

Module `StacksFrontier.AlgebraicGeometry.Divisors.RegularFlatRingMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat homomorphism `φ : R → A` of commutative rings, `isRegular_map_of_flat` says that a nonzerodivisor `t` of `R` maps to a nonzerodivisor of `A`. Flatness preserves injectivity of the multiplication-by-`t` map after tensoring with `A`; that tensor map is multiplication by `φ(t)`. Commutativity identifies left and right regularity. The statement requires no geometric hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/RegularFlatRingMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
