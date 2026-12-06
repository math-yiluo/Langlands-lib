# Local fibre dimension bounds from component generic points

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.HigherCodimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ Y locally of finite type, write D(x) for the local topological dimension at x of the fibre X_{f(x)}, and B = 𝒪_{Y,f(x)}. With B Noetherian and d ∈ ℕ:

- `topologicalKrullDimAt_fiber_add_one_le_of_genericPoints` assumes that every generic point η of an irreducible component of X through x has D(η) = d and f(η) ≠ f(x). Then D(x) + 1 ≤ d + dim B.
- `topologicalKrullDimAt_fiber_eq_of_target_dim_le_one` assumes dim B ≤ 1 and the same equalities D(η) = d, without requiring distinct images. Then D(x) = d.

For the inequality one first base changes to Spec B to apply the locally Noetherian version `topologicalKrullDimAt_fiber_add_one_le_of_forall_genericPoints`. Minimal primes of the source stalk correspond to generic points through x, and under the distinct-image hypothesis the ideal 𝔪_B 𝒪_{X,x} is contained in none of them. Thus the fibre stalk loses at least one in Krull dimension (`ringKrullDim_fiber_stalk_succ_le_of_genericPoints`, with Noetherian source stalk); adding the residue-field transcendence degree and using the dimension inequality gives the bound. The auxiliary `toENat_trdeg_le_of_fiberDimensionAt_eq` bounds the transcendence degree of κ(η) over κ(f(η)) by D(η) without requiring η to be generic. For equality in dimension at most one, bound each fibre component at its generic point, either using a source component generic point over the same base point or applying the inequality there. Specialization from a source component generic point gives the lower bound.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B2K](https://stacks.math.columbia.edu/tag/0B2K) | `topologicalKrullDimAt_fiber_add_one_le_of_genericPoints` |  |
| [0B2I](https://stacks.math.columbia.edu/tag/0B2I) | `topologicalKrullDimAt_fiber_eq_of_target_dim_le_one` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.1.13 | `topologicalKrullDimAt_fiber_eq_of_target_dim_le_one` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/HigherCodimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
