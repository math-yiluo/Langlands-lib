# The local dimension formula over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If X is locally of finite type over a field k, then at a point x its local topological Krull dimension equals the transcendence degree of κ(x) over k plus the Krull dimension of 𝒪_{X,x} (`AlgebraicGeometry.topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk`, with values in `WithBot ℕ∞` and the transcendence degree sent there by `Cardinal.toENat`). The k-algebra structure on κ(x) is induced by X → Spec k. The proof passes to an affine open U containing x, where `topologicalKrullDimAt_eq_affine_open` identifies the dimension of X at x with the local dimension of `PrimeSpectrum Γ(X, U)` at the corresponding prime; it then uses the dimension formula for the finite-type k-algebra Γ(X, U) and identifies the height of the corresponding prime with local-ring dimension. The local topological dimension and the residue field with its k-algebra structure are unchanged by this affine restriction.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A21](https://stacks.math.columbia.edu/tag/0A21) | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` | dimension_formula |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.3.4 | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` | special case |
| EGA | IV 17.15.8 | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` |  |
| EGA | IV 5.2.3 | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` |  |
| SGA | 1 II 5.8 | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` | partial |
| SGA | 1 II 5.9 | `topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk` | n = trdeg_k κ(x) + p |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Formula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
