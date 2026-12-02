# Auxiliary facts for the output of the two-place identity

Module: `Langlands.TraceFormula.TwoPlaceOutputHelpers`.

## Statements

* `nonempty_unitaryCentralCharacter_of_embedding ρ hρ hirr R hR emb j hj0 hj`: let `ρ` be an
  irreducible admissible representation of a topological group `H` and `R` a representation of a
  group `M` on a normed space `L` by isometries (`‖R a y‖ = ‖y‖`). Suppose a nonzero linear map
  `j` from the space of `ρ` to `L` satisfies `j (ρ g x) = R (emb g) (j x)` for a homomorphism
  `emb : H → M`. Then `ρ` has a unitary central character (`UnitaryCentralCharacter`).
* `distribution_eq_one_or_zero μG π hπ f hf ρ hρ hf0`: let `f` be a test function on a locally
  compact totally disconnected group with trace `1` on an admissible representation `π`. Suppose
  its trace on an admissible representation `ρ` vanishes whenever `ρ` is not equivalent to `π`.
  Then the trace on `ρ` is `1` (and `ρ ≅ π`) or `0`.
* `sum_filter_mul_eq_sum_subtype Q a b hb`: if the weights `b k` take the values `0` and `1` on the
  indices with `Q k`, then `∑_{Q k} a k · b k = ∑_{k : Q k ∧ b k = 1} a k`. The decidability of
  `Q` and the finiteness of the subtype are arbitrary.
* `exists_weightReindex H h₁ h₂` (reindexing an identity of weighted sums): suppose that for all
  `x` with `P x`

  `∑_{Q₁ k ∧ R₁ k} a₁ x k · b₁ k = ∑_{Q₂ k ∧ R₂ k} a₂ x k · b₂ k`,

  where the weights `b₁`, `b₂` do not depend on `x` and take the values `0` and `1` where `R₁`,
  resp. `R₂`, holds. Then there are predicates `S₁`, `S₂`, with `S₁ k ↔ (Q₁ k ∧ R₁ k) ∧ b₁ k = 1`,
  such that `∑_{S₂} a₂ x = ∑_{S₁} a₁ x` for all `x` with `P x`. The predicates `Q_j`, `R_j` and the
  weights are determined by the identity `H`, so the lemma applies to an identity without
  restating its summands.

## Proofs

*Central character.* Schur's lemma (`admissibleSchur_centralCharacter`) gives a locally constant
character `χ` of the center by which it acts. For `x` with `j x ≠ 0` and central `z`,
`‖χ(z)‖ · ‖j x‖ = ‖j (ρ z x)‖ = ‖R (emb z) (j x)‖ = ‖j x‖`, so `‖χ(z)‖ = 1`. The kernel of `χ` is
open since `χ` is locally constant.

*Trace `0` or `1`.* If `ρ ≅ π`, the traces agree (`Character.distribution_eq_of_equiv`);
otherwise the hypothesis gives `0`.

*Weights.* Rewrite the right side as a sum over the filter `Q k ∧ b k = 1`
(`Finset.sum_subtype`), and compare termwise using `b k ∈ {0, 1}`.

*Reindexing.* Take `S_j k :↔ (Q_j k ∧ R_j k) ∧ b_j k = 1` and apply
`sum_filter_mul_eq_sum_subtype` to both sides.
