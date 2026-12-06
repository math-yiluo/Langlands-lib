# Equality of localized graded maps on a Proj overlap

Module `StacksFrontier.AlgebraicGeometry.SegreGlue.Overlap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ℕ-graded commutative rings `A` (grading `𝒜`) and `B` (grading `ℬ`) in a common universe and graded ring maps `ψ, ψ' : 𝒜 →+*ᵍ ℬ`, `CrossComm` requires `ψ a * ψ' b = ψ' a * ψ b` for `a`, `b` homogeneous of the same degree. Under this hypothesis, for `f` homogeneous of degree `d`, `awayMap_comp_map_comm` equates the two maps from the degree-zero localization `A_{(f)}` to `B_{(ψ f · ψ' f)}`, one through `B_{(ψ f)}`, the other through `B_{(ψ' f)}`: writing an element as `a / fⁿ`, the hypothesis compares `a` with `fⁿ`, both of degree `n • d`.

For `d > 0`, `homOfLE_mapAwayHom_comm` gives the scheme version: on any open `W` contained in `D₊(ψ f)`, `D₊(ψ' f)` and `D₊(ψ f · ψ' f)`, the restrictions of the local morphisms `mapAwayHom` attached to `f` by `ψ` and by `ψ'` are equal. Both are restricted to `D₊(ψ f · ψ' f)` with `Proj.basicOpenToSpec_SpecMap_awayMap`, which reduces the claim to the ring statement. The containment in `D₊(ψ f · ψ' f)` is taken as a hypothesis although it follows from the other two.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreGlue/Overlap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
