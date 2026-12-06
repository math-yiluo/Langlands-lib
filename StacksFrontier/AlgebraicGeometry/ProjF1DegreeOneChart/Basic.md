# The affine functor of a standard Proj chart

Module `StacksFrontier.AlgebraicGeometry.ProjF1DegreeOneChart.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open `U ⊆ Y` of a scheme, `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.opensHomEquiv` identifies maps `X → Y` with inverse image of U all of X with maps `X → U`. Factorization uses the open immersion and its uniqueness follows by cancellation of that immersion. `specHomEquiv` is the spectrum–global sections adjunction, identifying maps `X → Spec B` with ring maps `B → Γ(X, 𝒪_X)`.

For an ℕ-graded commutative ring R and a homogeneous `r ∈ R_d` with `d > 0`, `chartHomEquiv` identifies morphisms `X → Proj R` landing in `D₊(r)` with ring maps `(R_r)₀ → Γ(X, 𝒪_X)`. It composes the open factorization, the affine identification `D₊(r) ≅ Spec (R_r)₀`, and the adjunction. No degree-one generation of R is assumed.

The module docstring also announces a morphism to `Proj` built from a ring map that sends a positive-degree element to a unit, and existence and uniqueness statements read off the bijection; none of these is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 2.2.4 | `specHomEquiv` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjF1DegreeOneChart/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.eq_of_chartHomEquiv_eq`, `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.exists_hom_chartHomEquiv_eq`, `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.fromOfIsUnit`, `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.fromOfIsUnit_preimage_basicOpen`, `Stacks.AlgebraicGeometry.ProjF1DegreeOneChart.map_irrelevant_eq_top_of_isUnit`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
