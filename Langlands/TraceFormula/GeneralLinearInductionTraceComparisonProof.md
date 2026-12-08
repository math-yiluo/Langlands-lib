# Comparison of the weighted simple trace formula for `GL_{ml}` with the simple trace formula for `GL_m` over a cyclic extension (proof)

Module `Langlands.TraceFormula.GeneralLinearInductionTraceComparisonProof`, namespace
`Langlands.TraceFormula`.

`generalLinearInductionTraceComparison : GeneralLinearInductionTraceComparisonStatement.{uK, uL}`
proves the statement with both universe parameters free and no added hypothesis. The statement
is in module `Langlands.TraceFormula.GeneralLinearInductionTraceComparisonStatement`. Its page
describes the data: the cyclic extension `L/K` of degree `l` with generator `σ`, the basis `b`,
the test functions `f = f₁ * f₂` on `H(𝔸_L) = GL_m(𝔸_L)` and `φ = φ₁ * φ₂` on
`G(𝔸_K) = GL_{ml}(𝔸_K)`, the character `ω` and the operator `M`. It also gives the three
hypotheses and the conclusion `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`. Below,
`ι = restrictionEmbedding b m : GL_m(L) → GL_{ml}(K)`. The functions `f¹` (`fOne`) and `φ¹`
(`φOne`) on the respective norm-one groups average `f` and `φ` over the positive real points of
the corresponding central split tori with normalized Haar measure. The character `ω¹`
(`ωOne`) is the restriction of `ω` to the norm-one group of `G`. The Lean proof calls the three
hypotheses `hMatch` (matching), `hOff` (vanishing of the weighted orbital integrals off
`ι(GL_m(L))`) and `hZero` (vanishing of `f¹` at the classes whose image under `ι` is not regular
semisimple). Like the statement module, this module declares local `IsAffine` and `Smooth`
instances for `GL_n` and local notations `GLₙ`, `Hₘ` and `Gₘₗ`.

The proof follows the comparison of the geometric sides in Henniart–Herb, *Automorphic
induction for `GL(n)` (over local non-archimedean fields)*, Duke Math. J. 78 (1995), 7.7
(printed pp. 167–168), and Henniart–Lemaire, *Formules de caractères pour l'induction
automorphe*, J. reine angew. Math. 645 (2010), 4.6. Both traces are finite sums over rational
classes. A class of `G(K)` that is regular elliptic at `v` and meets `ι(GL_m(L))` has exactly
`l` classes of `GL_m(L)` mapping to it. In the finite expansions, every nonzero scaled weighted
term has all `l` matches, each equal to the scaled term. Terms matched to a zero scaled weighted
term and unmatched terms of `H` vanish.

## Supporting module

`Langlands.BaseChange.CyclicInductionClassCount` proves the class count
`card_filter_restrictionEmbedding_conj`: for pairwise non-conjugate `r j ∈ GL_m(E)` that cover
every class of `GL_m(E)` whose image under `ι` is conjugate to a regular elliptic
`Q ∈ GL_{md}(F)`, exactly `d` indices `j` have `ι(r j)` conjugate to `Q`, provided one such class
exists. Its page gives the proof.

## Generic results in this module

- `sum_eq_mul_sum_of_pairing`: let `TH : Fin mH → ℂ`, `TG : Fin mG → ℂ`, `c : ℂ`, `l : ℕ` and a
  relation `P` between indices. Assume every `j` with `TH j ≠ 0` is related to some `k`, every
  `j` is related to at most one `k`, `P j k` implies `TH j = c · TG k`, and every `k` with
  `c · TG k ≠ 0` is related to exactly `l` indices `j`. Then `∑ TH = l · c · ∑ TG`. Proof: write
  `∑_j TH j` as the double sum `∑_j ∑_k [P j k] TH j` and exchange the sums. Each column sum is
  `l · c · TG k`.
- `exists_ne_zero_of_weightedOrbitalIntegral_ne_zero`: a nonzero weighted orbital integral of
  `f` at `δ` gives a conjugate `x⁻¹ δ x` at which `f` does not vanish.
- `TwistedGeometricMeasures.weightedTerm d ω f`: for bundled measures `d` at `δ`
  (`TwistedGeometricMeasures` from `Langlands.TraceFormula.SingleOrbitSimpleTrace`, for the
  identity automorphism), the term of the weighted simple trace formula. It is
  `vol(R_δ \ C_δ) · O_ω(f, δ)` if `ω` is trivial on the centralizer `C_δ` and `0` otherwise.
  `exists_ne_zero_of_weightedTerm_ne_zero`, `exists_ne_zero_of_term_ne_zero` and
  `TwistedGeometricMeasures.term_eq_zero` say that a nonzero term has a conjugate of `δ` at
  which `f` does not vanish.
- `SimpleWeightedGeometricExpansion R ω μG f t r` is the measure quantification of the geometric
  side of the weighted simple trace formula, `GeneralLinearSimpleWeightedTraceFormulaStatement`.
  `bundledWeightedTraceSum` evaluates it at a family of bundled measures:
  `t = ∑ j, (d j).weightedTerm ω f`. This is the weighted analogue of the Library's
  `bundledGeometricTraceSum`.
- `term_eq_mul_weightedTerm`: a term identity quantified over all compatible measures, in the
  form of `hMatch`, gives `d.term f_H = c · e.weightedTerm ω f_G` for bundled measures `d`, `e`.
  `weightedTerm_eq_zero` gives `e.weightedTerm ω f_G = 0` from a vanishing in the form of `hOff`.

## Matrix coordinates

For a number field `K`, these results use the Library's `mem_rationalNormOneSubgroup_gl_iff`,
`exists_rationalNormOne_gl` and `normOne_gl_ext` (module
`Langlands.TraceFormula.GeneralLinearBaseChangeNormPairing`) and `AdelicGL.rational_injective`.

- `isTwistedConjugate_of_conj_coordinates`: two norm-one points of `GL_n(𝔸_K)` with rational
  coordinates `a`, `b` such that `z⁻¹ a z = b` for some `z ∈ GL_n(K)` are conjugate under the
  rational norm-one subgroup.
- `exists_conj_coordinates_of_isTwistedConjugate`: the converse.
- `isRegularElliptic_of_localProjection_rational`: a matrix `g₀ ∈ GL_n(K)` whose image in
  `GL_n(K_v)` is regular elliptic is regular elliptic over `K`. The image is regular semisimple
  (`isRegularSemisimple_of_localProjection_rational`). The characteristic polynomial over `K_v`
  is the image of that over `K`, and a monic polynomial is irreducible if its image is.
- `nonempty_geometricMeasures_of_isRegularSemisimple`: bundled measures exist at a norm-one
  point whose rational coordinate is regular semisimple. Its centralizer is commutative
  (`centralizer_commutative_of_isRegularSemisimple`), so
  `nonempty_twistedGeometricMeasures_of_commutative` applies with
  `isDiscrete_rationalNormOneSubgroup`.

## Comparison from geometric expansions

`GeneralLinearGeometricExpansionAt` supplies representatives of distinct
rational conjugacy classes that are locally regular elliptic and cover every
rational class on which the test has a nonzero orbit function. Its last
argument specifies the expansion required for those representatives.

`GeneralLinearInductionFromGeometricExpansionsStatement` takes such
expansions for two functions on the norm-one groups, with the Haar measures
on the norm-one groups assumed right invariant. The upper expansion is
ordinary and the lower expansion is weighted. At related rational elements,
when either element is regular elliptic at its specified place, the bundled
terms match with a common scalar. The lower terms vanish off restriction of
scalars at the specified regular elliptic classes. The upper test vanishes
on the rational orbits whose restriction is not regular semisimple. The
conclusion compares the two expansion values with the product of the
common scalar and the extension degree.

1. **Coordinates and measures.** The proof chooses matrix coordinates `rc j ∈ GL_m(L)` and
   `qc k ∈ GL_{ml}(K)` of the representatives (`mem_rationalNormOneSubgroup_gl_iff`). Their
   images at `w` and `v` are regular elliptic, so they are regular semisimple, and
   `nonempty_geometricMeasures_of_isRegularSemisimple` gives bundled measures `dH j` at `r j`
   and `dG k` at `q k`. By `bundledGeometricTraceSum` and `bundledWeightedTraceSum`,
   `tH = ∑_j (dH j).term f¹` and `tG = ∑_k (dG k).weightedTerm ω¹ φ¹`.
2. **Pairing.** `sum_eq_mul_sum_of_pairing` is applied with the relation
   `P j k := ∃ y ∈ GL_{ml}(K), ι(rc j) · y = y · qc k`. Its four hypotheses:
   - *Every nonzero term of `H` is related.* Let `(dH j).term f¹ ≠ 0`. If `ι(rc j)` is not
     regular semisimple, `hZero` makes `f¹` vanish on the class of `r j`, so the term is zero
     (`TwistedGeometricMeasures.term_eq_zero`). Otherwise, let `ρ` be the rational norm-one point
     with coordinate `ι(rc j)` (`exists_rationalNormOne_gl`). Bundled measures `e` exist at `ρ`,
     and matching with `y = 1` gives
     `(dH j).term f¹ = c · e.weightedTerm ω¹ φ¹`. So the weighted term at `ρ` is nonzero, and
     `φ¹` does not vanish at some conjugate of `ρ`. By the covering property of `q`, `ρ` is
     conjugate to some `q k`, and `exists_conj_coordinates_of_isTwistedConjugate` gives
     `z⁻¹ (qc k) z = ι(rc j)`. Thus `y = z⁻¹` witnesses `P j k`.
   - *Uniqueness.* If `P j k` and `P j k'`, then `qc k` and `qc k'` are conjugate in
     `GL_{ml}(K)`. So `q k` and `q k'` are conjugate (`isTwistedConjugate_of_conj_coordinates`),
     and `k = k'` because the `q k` are pairwise non-conjugate.
   - *Matching.* If `P j k`, matching with `rc j` regular elliptic at `w` gives
     `(dH j).term f¹ = c · (dG k).weightedTerm ω¹ φ¹`.
   - *Count.* Let `c · (dG k).weightedTerm ω¹ φ¹ ≠ 0`. Then `qc k` is regular elliptic over `K`
     (`isRegularElliptic_of_localProjection_rational`). If no `ι(s)` were conjugate to `qc k`,
     the off-image hypothesis would make the weighted term zero, so some `s₀` with
     `ι(s₀) y₀ = y₀ · qc k` exists. `card_filter_restrictionEmbedding_conj` then gives exactly
     `l` related indices `j`. Its hypotheses: the `rc j` are pairwise non-conjugate in
     `GL_m(L)`, because the `r j` are pairwise non-conjugate
     (`isTwistedConjugate_of_conj_coordinates`). For the covering, let `ι(s) y = y · qc k`. Then
     `ι(s)` has the separable characteristic polynomial of `qc k`, so `s` is regular semisimple
     (`isRegularSemisimple_of_restrictionEmbedding`) and bundled measures `e` exist at the
     rational norm-one point with coordinate `s`. `hMatch` (with `qc k` regular elliptic at `v`)
     gives `e.term f¹ = c · (dG k).weightedTerm ω¹ φ¹ ≠ 0`. So `f¹` does not vanish at some
     conjugate of this point, which by the covering property of `r` is conjugate to some `r j`,
     and `exists_conj_coordinates_of_isTwistedConjugate` gives `z⁻¹ (rc j) z = s`.

   The conclusion is `tH = l · c · tG`, for every `c`, including `c = 0`.

## Proof of `generalLinearInductionTraceComparison`

`generalLinearSimpleTraceFormula` on the upper side and
`generalLinearSimpleWeightedTraceFormula` on the lower side give
integrability, the two trace class assertions, and the geometric
expansions of the two trace values. `term_eq_mul_weightedTerm` and
`weightedTerm_eq_zero` package the orbital hypotheses for the compatible
measure triples. `generalLinearInductionFromGeometricExpansions` then
compares the two trace values.

## Implementation notes

As in the base-change comparison module `Langlands.TraceFormula.GeneralLinearBaseChangeTraceComparisonProof`,
the main theorem marks `normOneSubgroup`, `rationalNormOneSubgroup`, `twistedCentralizer`,
`Global.AdelicGroupPoints.topologicalSpace`, `haarQuotientL2IntegratedAction` and
`fullAEL2CuspidalIntegratedAction` as locally irreducible, so that elaboration does not unfold
them. It uses `leftQuotientMeasurableSpace` and `leftQuotient_borelSpace` as local instances, and
`set_option maxHeartbeats 400000` and `maxRecDepth 4000`. The applications of the two trace
formulas pass the test-function hypotheses with `with_reducible exact`.
