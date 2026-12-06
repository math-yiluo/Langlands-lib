# A fraction-field basis from the original ring

Module `StacksFrontier.RingTheory.Trace.Discriminant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `B` be a commutative ring with fraction field `L`, and `K` a subfield over which `L` is finite. `Stacks.Trace.span_range_algebraMap_fractionRing_eq_top`: the image of `B` in `L` spans `L` as a `K`-vector space. For a fraction `x∕y` with `x, y ∈ B`, algebraicity of `y` over `K` writes `y⁻¹` as a polynomial `p(y)` with coefficients in `K`, so `x∕y` is a `K`-combination of the images of the elements `x yⁱ` of `B`.

`Stacks.Trace.exists_basis_mem_range_algebraMap`: `L` has a `K`-basis, indexed by `Fin n`, all of whose members lie in the image of `B`. A linearly independent subset of the image spanning `L` is extracted, and finite dimensionality makes the index finite.

The module docstring also announces that the discriminant of such a basis is a nonzero element of a normal domain `A` with fraction field `K`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Trace/Discriminant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Trace.exists_basis_mem_range_algebraMap_discr_ne_zero`, `Stacks.Trace.exists_ne_zero_algebraMap_eq_discr`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
