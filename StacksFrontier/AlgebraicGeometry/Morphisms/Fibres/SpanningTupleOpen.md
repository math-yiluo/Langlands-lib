# Polynomial functions evaluated at an affine-space point

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.SpanningTupleOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, an index type I, and a tuple `a : I → R`, the R-point of `𝔸^I_R` determined by a pulls a polynomial function F back to `F(a)` (`AlgebraicGeometry.AffineSpace.homOfVector_appTop_ΓIso_inv_map`). Identify polynomial functions via the global-functions isomorphisms. Both ring maps agree on constants because the point is over the base, and on variables because the point has the chosen coordinates. No field hypothesis is needed. The open of spanning tuples that the module docstring describes is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/SpanningTupleOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.SpanningTuple.exists_mem_spanningOpen_and_span_eq_top`, `Stacks.SpanningTuple.mem_spanningOpen_iff`, `Stacks.SpanningTuple.nonempty_spanningOpen`, `Stacks.SpanningTuple.spanDetFunction`, `Stacks.SpanningTuple.spanDetFunction_ne_zero`, `Stacks.SpanningTuple.spanningOpen`, `Stacks.SpanningTuple.tuplePoint`, `Stacks.SpanningTuple.tuplePoint_appTop_spanDetFunction`, `Stacks.SpanningTuple.tupleSpace`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
