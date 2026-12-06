# Idempotents and disjoint open covers

Module `StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An idempotent section whose nonvanishing open is empty is zero (`Stacks.AlgebraicGeometry.ProperGeomConnected.eq_zero_of_isIdempotentElem_of_basicOpen_eq_bot`): each germ is a nonunit idempotent in a local ring, so its complement is a unit and annihilates it. For a preconnected open U, the disjoint nonvanishing opens of e and `1 − e` cover U; one is empty, so `e = 0` or 1 (`isIdempotentElem_eq_zero_or_one`). The formal statement does not require U nonempty.

`bijective_piRestrict` gives bijectivity of restriction from global functions to the product of functions on a pairwise disjoint open cover. Compatibility on distinct members is automatic on empty overlaps, and the sheaf axiom gives unique gluing. This result does not require properness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperGeomConnected/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
