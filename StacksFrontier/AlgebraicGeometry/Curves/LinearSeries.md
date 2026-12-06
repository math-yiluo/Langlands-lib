# Degree-zero cohomology when the global functions are constants

Module `StacksFrontier.AlgebraicGeometry.Curves.LinearSeries`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `finrank_cohomologyOverField_unit_zero_eq_one` says that the zeroth cohomology of the structure sheaf of a scheme over `k` has dimension one if the canonical map `k → Γ(X,𝒪_X)` is an isomorphism. The zeroth right derived functor of evaluation agrees with evaluation itself, and the scalar restriction along the structure morphism makes the canonical ring isomorphism a `k`-linear isomorphism from `k`. The statement applies to any scheme over the field `k`; it needs neither a curve nor a proper morphism. The module docstring also announces linear series, tensor powers and the bounds of Tag 0CCS for them; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/LinearSeries.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 2 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
