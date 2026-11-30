# Trace expansion over the irreducible cuspidal summands of the canonical `L²([G])`

Let `G` be a connected reductive affine group of locally finite type over a number field `F`,
`L²([G])` the canonical space `Lp ℂ 2 (canonicalMeasure F G)` of square-integrable functions on
`[G] = A_G G(F) \ G(𝔸_F)`, and `π` its right regular representation
(`canonicalL2RightAction`).

## Main result

`canonicalCuspidalSummandExpansion F G hG` gives a type `J` and closed subspaces `P j` of
`L²([G])` with the following properties.

1. Every `P j` is an irreducible closed invariant subspace of `π`
   (`IsIrreducibleSubrepresentation`).
2. Every `P j` lies in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`.
3. The `P j` are pairwise orthogonal: for `j ≠ k`, `x ∈ P j` and `y ∈ P k`, `⟪x, y⟫ = 0`.
4. Let `f` be integrable on `G(𝔸_F)`. Suppose `R(f) = canonicalIntegratedAction F G hG f hf` is
   trace class and takes all values in the cuspidal subspace. Then the compression
   `P_j ∘ R(f) ∘ ι_j` of `R(f)` to every `P j` is trace class, and the traces of the compressions
   have sum `tr R(f)`.

Item 4 assumes that `R(f)` has cuspidal range. The module
`GeneralLinearCanonicalCuspidalImage` proves this for `GL_n` and test functions that are
cuspidal at one finite place.

## Hilbert space lemmas

- `isTraceClass_and_operatorTrace_eq_of_intertwines`: if a linear isometric equivalence
  `U : E ≃ H` satisfies `U ∘ A = B ∘ U` and `A` is trace class, then `B` is trace class with the
  same trace. This follows from `B = U A U⁻¹` and trace cyclicity (`operatorTraceCyclicity`).
- `linearIsometry_compression_intertwines` and `linearIsometryEquivMap`: let `L` be a linear
  isometry with `L ∘ A = B ∘ L` and `W` a complete subspace. Then `W ≃ W.map L` intertwines the
  compression of `A` to `W` with the compression of `B` to `L(W)`. The projection onto `L(W)`
  commutes with `L` (`LinearIsometry.map_starProjection`).
- `isIrreducibleSubrepresentation_map_of_intertwines`: an intertwining linear isometry from a
  Hilbert space carries an irreducible closed invariant subspace `W` to an irreducible closed
  invariant subspace `L(W)`. The image is closed because `L` is a closed embedding. A closed
  invariant `Q ≤ L(W)` pulls back to a closed invariant subspace of `W`, so it is `0` or `L(W)`.
- `hasSum_compression_trace_of_isometry`: let `U : E ≃ H` intertwine `B` with a trace-class
  `A`, let `B` take values in a complete subspace `C` of `E`, and let `C` be the Hilbert sum of
  subspaces `W k`. Then the compressions of `A` to the images `P k` of the `W k` in `H` are trace
  class and their traces sum to `tr A`. `B` is trace class with `tr B = tr A` by the first lemma.
  Part 1 of `hilbertSumTrace` gives the same for the compression of `B` to `C`, part 2 splits that
  trace over the `W k`, and the second lemma moves each summand to `P k`.

## Proof of the main result

The proof uses the positive-quotient model of `L²([G])` attached to the canonical split
component (`canonicalTorus`, `canonicalComponent`). In that model,
`groupSchemeFullAEL2CuspidalCompactness` and `groupSchemeFullAEL2CuspidalDecomposition` write the
cuspidal subspace `C` as a Hilbert sum of irreducible closed invariant subspaces `W`, indexed by
a set `A`. The isometry `canonicalL2Equiv` carries the model onto `L²([G])` and intertwines the
right actions (`canonicalL2Equiv_rightAction`) and the integrated actions
(`splitComponentL2Equiv_integratedAction`).

Take `J = A` and let `P W` be the image of `W` under the composite isometry `L` from `C` to
`L²([G])`.

- Irreducibility is `isIrreducibleSubrepresentation_map_of_intertwines`.
- Cuspidality follows from `mem_canonicalFullAEL2CuspidalSubmodule_iff`.
- Orthogonality follows from the orthogonality of the Hilbert sum, since `L` preserves inner
  products.
- For the trace expansion, the model operator `B = haarQuotientL2IntegratedAction … f` takes
  values in `C`, because `R(f)` has cuspidal range. `hasSum_compression_trace_of_isometry`
  applies.

The decomposition of the cuspidal spectrum is Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Theorem 9.1.2 and Corollary 9.1.3, in the form of the Library
statements named above.
