# The degree-one generator on a standard open

Module `StacksFrontier.AlgebraicGeometry.ProjDegreeOneTriv.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring `S`, `f ∈ S₁`, and an open `W ⊆ D₊(f)`, `degreeOneSection` is the restriction to `W` of the global section of `𝒪(1)` attached to `f`. Its pointwise value is `f / 1`, as is that of the trivializing fraction by `trivializingFun_one`. Thus `degreeOneSection_eq_trivializingSection` identifies the two sections by pointwise equality, and `bijective_smul_degreeOneSection` transfers the sectionwise trivialization: multiplication by `degreeOneSection` is a bijection from `𝒪(W)` onto `𝒪(1)(W)`.

If `S₁` generates `S` over `S₀`, `exists_mem_basicOpen_degreeOne` applies the standard-open cover theorem to find such an `f` at every point. Generation is not needed for the single-open assertions.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 3.1.6 | `exists_mem_basicOpen_degreeOne` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjDegreeOneTriv/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjDegreeOneTriv.existsUnique_smul_degreeOneSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
