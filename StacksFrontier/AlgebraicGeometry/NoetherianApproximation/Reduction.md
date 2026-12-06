# Covering a scheme by a chosen open and finitely many affine opens

Module `StacksFrontier.AlgebraicGeometry.NoetherianApproximation.Reduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A quasi-compact scheme can be covered by any chosen open together with finitely many affine opens.

`AlgebraicGeometry.Scheme.exists_finite_affineOpens_sup_eq_top` takes a quasi-compact scheme `S` and an arbitrary open `U`. It gives a natural number `n` and affine opens indexed by `Fin n` whose union with `U` is all of `S`.

The complement of `U` is closed in the quasi-compact space, hence compact. The proof takes a finite subcover of this complement from the affine opens of `S` and reindexes it by `Fin n`.

This is the covering reduction used in Tag 07RN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NoetherianApproximation/Reduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
