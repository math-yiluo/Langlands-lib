# Serre conditions ascend along flat maps

Module `StacksFrontier.RingTheory.Serre.FlatAscent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a flat map of Noetherian rings, regularity in bounded codimension and Serre’s depth bound each ascend when the base and every fibre satisfy the corresponding condition.

## Results

- `property_Rk_of_flat_of_fibre_of_base` assumes `HasPropertyRk` for R and every fibre of the flat Noetherian algebra R → S. It gives regularity of S at every prime of height at most k.
- `min_le_depth_atPrime_of_flat` assumes depth at least min(k, dim) at every prime localization of R and every prime localization of every fibre ring. Under the same flatness and Noetherian hypotheses it gives this inequality at each prime localization of S.
- `isRegularLocalRing_of_flat_of_regular_closedFibre` proves regularity of B for a flat local map A → B of Noetherian local rings with regular base and regular closed fibre. The local depth lemma `Stacks.Serre.DepthConditionAscent.min_le_depth_self_of_flat` combines the depth bounds at the closed points of the base and closed fibre into the bound at the target’s closed point.

The proofs localize at a prime q of S over p of R and identify the closed fibre of the local map with the corresponding localization of the fibre at p. For regularity, the height formula bounds the base and fibre heights by k, and the images of generators of the base maximal ideal, together with lifts of generators of the closed fibre’s maximal ideal, bound the target’s embedding dimension. For the depth statement, depth additivity and the height inequality combine with min(k, x + y) ≤ min(k, x) + min(k, y).

Both statements take k in ℕ. The regularity theorem uses `fibreRing` with S as the first tensor factor. The depth theorem uses `Ideal.Fiber` with κ(p) first, and expresses the bound with `Module.stacksDepth` in `WithBot ℕ∞`. A fibre with no primes contributes no inequalities.

## References

Tag 033A gives regularity ascent, Tag 0339 gives depth-condition ascent, and Tag 031E gives the local regularity step. Tag 031P and Tag 00LI give the Serre conditions and depth convention. Tag 00ON, Tag 00OM, and Tag 0337 supply the height and depth formulas.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [033A](https://stacks.math.columbia.edu/tag/033A) | `property_Rk_of_flat_of_fibre_of_base` |  |
| [0339](https://stacks.math.columbia.edu/tag/0339) | `min_le_depth_atPrime_of_flat` | Property `(S_k)` is spelled out from Definition 031P as the inequality `min{k, dim(A_𝔮)} ≤ depth(A_𝔮)` at every prime, with `Module.depth` (Tag 00LI) along the maximal ideal of `Localization.AtPrime 𝔮` and `ringKrullDim` for the dimension, as in Tags 031Q, 031S and 0352, the inequality being read in `WithBot ℕ∞`; the fibre ring `S ⊗_R κ(𝔭)` is `Ideal.Fiber 𝔭 S`, and the ring map is an `Algebra R S` instance with `Module.Flat R S`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.3.3 | `isRegularLocalRing_of_flat_of_regular_closedFibre` |  |
| EGA | IV 17.5.8 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | (iii) |
| EGA | IV 6.5.1 | `isRegularLocalRing_of_flat_of_regular_closedFibre` |  |
| EGA | IV 6.5.2 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | (ii), special case |
| EGA | IV 7.5.1.1 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | special case |
| EGA | IV 7.5.3 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | more general |
| EGA | IV 7.5.4 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | (iii), special case |
| SGA | 1 I 9.1 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | ascent |
| SGA | 6 X 7.7 | `isRegularLocalRing_of_flat_of_regular_closedFibre` | special case |
| EGA | IV 6.5.3 | `property_Rk_of_flat_of_fibre_of_base` | (ii), affine case |
| EGA | IV 17.5.8 | `property_Rk_of_flat_of_fibre_of_base` | (iii) |
| EGA | IV 7.3.8 | `property_Rk_of_flat_of_fibre_of_base` | (v_n), special case |
| SGA | 6 X 7.7 | `property_Rk_of_flat_of_fibre_of_base` | special case |
| EGA | IV 6.4.1 | `min_le_depth_atPrime_of_flat` | (ii), affine E=O,F=O |
| EGA | IV 12.1.5 | `min_le_depth_atPrime_of_flat` | (i), F=O_X, G=O_Y |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Serre/FlatAscent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 15 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
