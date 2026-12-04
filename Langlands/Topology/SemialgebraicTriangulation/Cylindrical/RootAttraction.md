# Continuity of the complex roots of the specializations

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.RootAttraction`. It proves the
weak form of continuity of roots used to build the root sections over a base set: a complex root
of a specialization attracts roots of the specializations at nearby base points. The proof of
Proposition 2.16 in M. Coste, *An introduction to semialgebraic geometry* (printed p. 34) uses
the continuity of roots in the form CR: each small disc about a root `zᵢ` at `a'` contains, for
`b'` near `a'`, exactly `mᵢ` roots counted with multiplicity. This module proves only that each
such disc contains at least one root, from the factorization of a complex polynomial into linear
factors; combined with a constant number of distinct roots (`matching_of_card`) this gives the
same conclusion that each disc contains exactly one distinct root, which is how Coste's
argument continues.

## Definitions

- `specC x P : ℂ[X]` (an `abbrev`): the complexification `(spec x P).map Complex.ofRealHom` of the
  specialization at `x` of `P : (MvPolynomial (Fin n) ℝ)[X]`.

## Results

- `pow_card_le_norm_prod` and `norm_lc_mul_pow_le_norm_eval`: if every complex root of
  `f : ℂ[X]` is at distance at least `r ≥ 0` from `α`, then
  `‖lc f‖ * r ^ deg f ≤ ‖f.eval α‖`. The proof writes `f = lc f * ∏ (X - β)` over the roots with
  multiplicity (`C_leadingCoeff_mul_prod_multiset_X_sub_C`,
  `IsAlgClosed.card_roots_eq_natDegree`) and bounds each factor `‖α - β‖ ≥ r`.
- `LcConst.natDegree_specC`, `LcConst.specC_ne_zero`: under `LcConst P`, every `specC x P` is
  nonzero of degree `P.natDegree`.
- `eventually_exists_root_near` (root attraction): if `LcConst P`, `α` is a root of `specC x0 P`
  and `r > 0`, then for all `x` near `x0` the polynomial `specC x P` has a root within distance
  `r` of `α`. Indeed `x ↦ (specC x P).eval α` is continuous (`continuous_evalC_spec`) and vanishes
  at `x0`, so near `x0` it is smaller in norm than `|c| * r ^ deg P`, where `c` is the constant
  leading coefficient; if no root were within `r` of `α`, the previous bound would contradict
  this.
- `matching_of_card`: let `R0, R` be finite sets of complex numbers with `R0` `2 r`-separated,
  `R.card = R0.card`, and every point of `R0` within `r` of a point of `R`. Then every point of
  `R` is within `r` of a point of `R0`, and each open disc of radius `r` about a point of `R0`
  contains only one point of `R`. The map choosing for each point of `R0` a nearby point of `R`
  is injective by separation, hence surjective by cardinality
  (`Finset.surj_on_of_inj_on_of_card_le`).
- `specC_eval_ofReal`: at a real argument `t` the complexified specialization takes the value
  `((spec x P).eval t : ℂ)`; `specC_eval_conj`: it commutes with complex conjugation, so the
  complex roots of `specC x P` are closed under conjugation.
