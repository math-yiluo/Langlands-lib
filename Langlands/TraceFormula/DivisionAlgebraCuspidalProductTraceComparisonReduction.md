# The cuspidal trace comparison for restricted tensor products, from the tensor comparison

The theorem `divisionAlgebraCuspidalProductTraceComparison_of_prerequisites` proves

`DivisionAlgebraCuspidalSimpleTraceComparisonStatement →
 DivisionAlgebraRestrictedTestRegularityStatement →
 DivisionAlgebraCuspidalProductTraceComparisonStatement`.

The conclusion adapts the global trace identity of Deligne–Kazhdan–Vignéras 1984, §B.1.a
(printed p. 78), between `G = GL_n` and the unit group `D = Aˣ` of a central division algebra
of dimension `n²` over a number field `F`. The adaptation uses two designated finite places
`p₁ ≠ p₂` at which `A` has division charts, `A` being split at every other place. For `n > 1`
these are exactly the ramified places of `A`; the statement also allows `n = 1`, where `A = F`
and no place ramifies. At `p₁` and `p₂` the components are matching functions, elliptic
supported on the split side and regular supported on the division side. At a further finite
place `u` a component has vanishing constant terms (`HasVanishingConstantTerms`): its integrals
along the unipotent radicals of the proper standard block parabolic subgroups vanish, which is
the local condition that makes the global function supercuspidal in the sense of
Deligne–Kazhdan–Vignéras 1984, §A.1.b (printed pp. 42–43). The trace is taken on the whole space
`L²([G])`. The quotients are by the positive
split centre and use `Measure.haar` on the adelic groups, instead of the source's fixed central
character and compatible measures (§A.1.a, printed pp. 41–42). The constant is an explicit
scalar fixed by the volumes of product sets. `DivisionAlgebraCuspidalProductTraceComparisonProof.md`
lists these differences from the source.

The first hypothesis is the simple trace comparison for a finite sum of tensors on the split
side, under matching of the rational orbital terms: the comparison of simple trace formulas
behind §B.1.a, for the canonical quotients by the positive split centre. The second is the
regularity of restricted product tests on the unit group. The compactness of the norm-one
automorphic quotient of `D` is `divisionAlgebraUnitsCompactQuotient`.

The volume identity, the integral levels and the identification of the constant with the
Haar scales are derived in the Library for this setting; they are not taken from the
sources.

The proof follows `cuspidalRangeProductTraceComparison_of_charts` (module
`DivisionAlgebraCuspidalRangeProductTraceComparisonReduction`) and uses its auxiliary
statements. The two differences are the roles of the places (here the cuspidal component sits
at an auxiliary place `u`, and both `p₁`, `p₂` carry elliptic supported functions) and the
volume identity for the constant.

## The comparison for integral charts

`cuspidalProductTraceComparison_of_integralCharts` fixes split charts
`C : DivisionAlgebraAwayCharts A n p₁ p₂` whose exceptional set is contained in `{p₁, p₂}` and
whose levels at every finite place `p ≠ p₁, p₂` are the preimages of `GL_n(O_p)`
(`glIntegralSubgroup F n p`) under `finiteSplitPointEquiv A n p (C.finite p _ _)`. It proves,
for the Haar measures `m₁`, `m'₁`, `m₂`, `m'₂` on `GL_n(F_{p₁})`, `Δ₁ˣ`, `GL_n(F_{p₂})`, `Δ₂ˣ`,
that there is `c > 0` with the following two properties.

1. Volume identity. For every Haar measure on `G(F_∞)` and measurable sets `W ⊆ G(F_∞)`,
   `V_j ⊆ GL_n(F_{p_j})`, `V'_j ⊆ Δ_jˣ` (the conditions that their measures are nonzero and
   finite are hypotheses of the statement and are not used),

   `c · haar_{G(𝔸)}(B_G) · m'₁(V'₁) · m'₂(V'₂) = haar_{D(𝔸)}(B_D) · m₁(V₁) · m₂(V₂)`,

   where `B_G` is the set of `y ∈ G(𝔸)` with `y_∞ ∈ W`, `y_{p_j} ∈ V_j` (through
   `localGLEquiv`) and `y_p ∈ GL_n(O_p)` for the other finite places, and `B_D` is the set of
   `y ∈ D(𝔸)` whose infinite component read through `finiteAlgebraInfiniteUnitEquiv`,
   `C.infinite` and `GeneralLinearGroupPoints.infiniteEquiv` lies in `W`, with
   `t_j(y_{p_j}) ∈ V'_j` and `y_p ∈ C.levels p` for the other finite places.
2. Trace identity. For every finite set `S ∋ p₁, p₂` of finite places, archimedean kernel
   `fInf`, local Schwartz–Bruhat functions `floc p` on `GL_n(F_p)`, and `f'₁`, `f'₂` on
   `Δ₁ˣ`, `Δ₂ˣ` with `floc p_j` elliptic supported, `f'_j` supported in the regular set,
   `floc p_j` and `f'_j` matching for `m_j`, `m'_j`, and `floc u` with vanishing constant
   terms at some `u ∈ S`, `u ≠ p₁, p₂`: if `f` is the restricted product of `fInf` and the
   `floc p` with `GL_n(O_p)` outside `S`, and `f'` is the restricted product of the same
   archimedean kernel read through `C.infinite`, components `φ' p` equal to `f'_j` through
   `t_j` at `p_j` and to `floc p` through `C.finite p` at the other places of `S`, and the
   levels `C.levels p` outside `S`, then `f`, `f'` are adelic test functions, they are
   integrable, `R(f')` on `L²([D])` and `R(f)` on `L²([G])` are trace class, and
   `tr R(f') = c · tr R(f)`.

The constant is `c = k⁻¹`, where `k > 0` is the scale of `exists_productOrbitalScale` for the
charts `C`; that theorem also gives `k = κ / c₂` with the Haar measure identities defining `κ`
and `c₂`.

### Proof

1. The volume identity is `DivisionAlgebraAwayCharts.haar_box_eq_of_scales` (module
   `DivisionAlgebraBoxVolumeComparison`), applied to the Haar measure identities that
   `exists_productOrbitalScale` provides together with `k`, after substituting `k = κ / c₂`.
2. Since `C.exceptional ⊆ {p₁, p₂} ⊆ S`, the hypotheses of `exists_productOrbitalScale` hold
   for `S`. `eq_adelicTestTensor_of_factorization` identifies `f` with the tensor of `fInf`
   and `finiteTest F n S floc`, an adelic test function by
   `isAdelicTestFunction_adelicTestTensor`. The regularity statement and
   `chartedFactors_locallyConstant` show that `f'` is an adelic test function.
3. `simpleTraceComparison_singleTensor` (the tensor comparison for a single tensor) is
   applied to `f` and to the division test `k · f'`, with the cuspidal place `u` and the
   elliptic place `p₁`:
   * the unipotent integrals of the finite test vanish at `u` because `floc u` has vanishing
     constant terms (`finiteTest_twoBlock_vanishing`);
   * the support of the tensor is regular elliptic at `p₁` because `floc p₁` is elliptic
     supported (`isRegularElliptic_of_mem_tsupport_productTest`);
   * the canonical average of `k · f'` is `k` times that of `f'`
     (`canonicalNormOneAverage_const_mul`), and the latter vanishes on the conjugates of
     rational points with inseparable reduced characteristic polynomial because `f'₂` is
     supported in the regular set (`canonicalNormOneAverage_eq_zero_of_inseparable` at `p₂`);
   * at corresponding rational points the orbital integrals of the canonical averages of `f`
     and `k · f'` agree (`exists_productOrbitalScale`, which factors the global orbital
     integrals of product functions into local ones, as in Deligne–Kazhdan–Vignéras 1984,
     §A.1.c, printed p. 44, and Getz–Hahn 2024, Lemma 17.8.3, printed pp. 463–464, and applies
     the local matching at `p₁`, `p₂`);
   * the orbital integrals of the canonical average of `f` vanish at regular elliptic
     rational points whose characteristic polynomial does not occur in `A`
     (`canonicalOrbitalIntegral_eq_zero_of_no_division_parameter`): such a point fails to be
     elliptic at at least one of `p₁`, `p₂`, because a rational polynomial irreducible at both
     division places is the reduced characteristic polynomial of an element of `A`
     (`exists_rational_reducedCharpoly_of_irreducible_at_division_places`, an instance of the
     local criterion for maximal subfields of a division algebra over a number field,
     Platonov–Rapinchuk 1994, §1.5.1, printed p. 38); and the local orbital integrals of
     `floc p₁`, `floc p₂` vanish off the elliptic set, the first part of their matching
     hypotheses.
4. The comparison gives integrability of `k · f'` and `f`, trace class of `R(k · f')` and
   `R(f)`, and `tr R(k · f') = tr R(f)`. Hence `f'` is integrable, and since
   `R(f') = k⁻¹ · R(k · f')` (`canonicalIntegratedAction_const_mul`), `R(f')` is trace class
   with `tr R(f') = k⁻¹ · tr R(f)`.

## The statement

In `divisionAlgebraCuspidalProductTraceComparison_of_prerequisites`, `A` is a division ring
because it embeds in the division algebra `Δ₁` (`divisionRing_of_divisionChart`), and
`nonempty_divisionAlgebraAwayCharts` provides split charts `C` from the splitting hypotheses
at the finite places other than `p₁`, `p₂` and at infinity. The charts
`DivisionAlgebraAwayCharts.twoPlace C` (module `DivisionAlgebraTwoPlaceAwayCharts`) have
exceptional set `{p₁, p₂}` and the integral levels (`mem_integralLevels_iff`), so the
comparison for integral charts applies to them. The data `s`, `sInf`, `U'` of the statement
are `C.twoPlace.finite`, `C.twoPlace.infinite` and `C.twoPlace.levels`; their integrality,
cofinite membership and openness and compactness are the fields of `C.twoPlace`, and the
levels at the places `p ≠ p₁, p₂` are the preimages of
`integralSubgroup (Fin n) O_p` under `finiteAlgebraPlaceUnitEquiv` followed by the units map of
`C.finite p` (`DivisionAlgebraAwayCharts.integralLevels_finite`).
