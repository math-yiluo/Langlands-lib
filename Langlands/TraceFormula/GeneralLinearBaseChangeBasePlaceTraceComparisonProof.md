# Comparison of the simple trace formula for `GL_n` with its twisted form: the base-place form (proof)

Module `Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonProof`, namespace
`Langlands.TraceFormula`.

`generalLinearBaseChangeBasePlaceTraceComparison :
GeneralLinearBaseChangeBasePlaceTraceComparisonStatement.{u}` proves the published statement
with its universe parameter free and no added hypothesis. The statement is in module
`Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`. Its page
describes the data, the support hypotheses at the finite place `v` of `K`, the two hypotheses
(matching at norms whose `GL_n` point is regular elliptic at `v`, vanishing off norms) and the
conclusion `tr (R(φ) ∘ I_θ) = c · tr R(f)`. The module repeats the statement module's local
`IsAffine` and `Smooth` instances for `GLₙ` and its local notations `GLₙ`, `Wₙ`,
`Θₙ = normOneAut K (unitGaloisAut K L GLₙ σ)`.

The proof is the comparison of the twisted and untwisted simple trace formulas in
Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*,
Chapter 1, §4, (4.4)–(4.6), with the ellipticity conditions of both test functions at one place
of the base field, as in Henniart–Lemaire, *Changement de base et induction automorphe pour
GL_n en caractéristique non nulle*, II.6.4–II.6.6. It follows the route of the section "Why the
two changed hypotheses suffice" and the proof sketch on the statement's page. The term pairing
is the one of `generalLinearBaseChangeTraceComparison` (module
`Langlands.TraceFormula.GeneralLinearBaseChangeTraceComparisonProof`). The twisted side is
`generalLinearRationalEllipticTwistedTraceFormula`, whose support hypothesis is rational
σ-ellipticity. In the matching step every `GL_n` point that is paired is regular elliptic at
`v`.

## Results used

- `generalLinearRationalEllipticTwistedTraceFormula` (module
  `Langlands.TraceFormula.GeneralLinearRationalEllipticTwistedTraceFormulaProof`): the simple
  twisted trace formula for `Res_{L/K} GL_n` when every contributing rational point is
  rationally σ-elliptic.
- `generalLinearSimpleTraceFormula` (module
  `Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof`): the simple trace formula for
  `GL_n` with regular elliptic support at `v`.
- `weilGeneralLinearRationalSigmaEllipticity` (module
  `Langlands.TraceFormula.WeilGeneralLinearRationalSigmaEllipticity`): a rational point of
  `Res_{L/K} GL_n` with σ_v-elliptic component at a finite place `v` is rationally σ-elliptic.
- `atPlace_positivePointMap_mul` (module `Langlands.TraceFormula.PositiveAverageOrbitSupport`):
  multiplication by a positive real point `a ∈ A⁺` does not change the component at a finite
  place.
- `localPointsEquiv_atPlace_adelicAut` and `isCyclicAlgebra_localGalois` (module
  `Langlands.TraceFormula.GeneralLinearBaseChangeLocal`): the component at `v` of `Θ` is the
  entrywise action of `σ_v`, and `E_v` is a cyclic `K_v`-algebra of degree `l` with automorphism
  `σ_v`.
- `rationalWeilGLEquiv`, `localPointsEquiv_atPlace_rational` and `localize_normAssociated`
  (module `Langlands.TraceFormula.RationalLocalGeneralLinear`): the matrix in `GL_n(L)` of a
  rational point of `Res_{L/K} GL_n`, its image in `GL_n(E_v)` as the component at `v`, and the
  passage of an association `IsNormAssociated σ l δ γ` over `K` to `K_v`.
- `cyclicNormLemma` (module `Langlands.BaseChange.CyclicNormLemma`), part (1b): two elements of
  `GL_n(K_v)` associated with the same element of `GL_n(E_v)` are conjugate.
- The norm relation `BaseChangeNormRelated` and its properties (module
  `Langlands.TraceFormula.GeneralLinearBaseChangeNormPairing`), the centralizer isomorphism
  `exists_baseChangeCentralizerEquiv`, `isRegularSemisimple_of_localProjection_rational` and
  `centralizer_commutative_of_isRegularSemisimple` (module
  `Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv`), `orbitalMatch_toMonoidHom`
  and `baseChange_orbitalIntegral_eq_zero` (module
  `Langlands.TraceFormula.GeneralLinearBaseChangeTermMatching`), and the pairing theorem
  `geometricExpansion_eq_mul_of_termPairing_continuousMulEquiv` (module
  `Langlands.TraceFormula.BaseChangeTermPairing`).

## Auxiliary results of the module

### Rational coordinates

`cyclicWeilAdelicMap_rationalWeilGLEquiv` says that for a rational point `q` of
`Res_{L/K} GL_n`, `cyclicWeilAdelicMap K L n (rational q) = AdelicGL.rational L n
(rationalWeilGLEquiv K L n q)`. The adelic coordinate of `q` is the diagonal image of the matrix
that also gives its local components. The module
`Langlands.TraceFormula.WeilGeneralLinearRationalSigmaEllipticity` proves the same identity
as a private lemma, so the proof is repeated here with its two private helpers
(`basePlace_baseChange_affineEntry`, `basePlace_baseChange_rationalMatrix`). The Weil
restriction carries rational points to rational points
(`AdelicWeilRestriction.adelicPointsEquiv_rational`), the base-change isomorphism of `GL_n` is
natural (`AdelicGroupPoints.rational_naturality`), and the matrix of the projected ground point
is computed entrywise.

### Local lemmas at `v`

- `isSigmaElliptic_of_twistedConj`: in `GL_n(E)` with `σ ^ l = 1`, if `x⁻¹ δ σ(x)` is σ-elliptic
  then so is `δ`. It applies `IsNormAssociated.twistedConj` with `x⁻¹` and `1` and simplifies
  with `group`.
- `localPointsEquiv_atPlace_twistedConj`: the component at `v` of `x⁻¹ r Θ(x)` is
  `X⁻¹ R σ_v(X)`, where `R` and `X` are the components of `r` and `x`. It uses
  `localPointsEquiv_atPlace_adelicAut` and the multiplicativity of `AdelicGroupPoints.atPlace`
  and `localPointsEquiv`.
- `isSigmaElliptic_atPlace_of_twistedConj`: if the component at `v` of `x⁻¹ r Θ(x)` is
  σ_v-elliptic, so is that of `r`. This combines the two previous lemmas with
  `σ_v ^ l = 1` from `isCyclicAlgebra_localGalois`.
- `isSigmaElliptic_atPlace_of_positiveAverage_ne_zero`: let `φ` have σ_v-elliptic component at
  `v` on its closed support, and suppose `∫_{A⁺} φ(a · x⁻¹ r θ(x)) da ≠ 0` for some norm-one
  `x`. Then the component of `r` at `v` is σ_v-elliptic. The integrand is nonzero at some `a`,
  so `a · x⁻¹ r Θ(x)` lies in `tsupport φ`. Its component at `v` is that of `x⁻¹ r Θ(x)` by
  `atPlace_positivePointMap_mul`, since the central torus is split. The previous lemma then
  applies.
- `isRegularElliptic_atPlace_of_baseChangeNormRelated`: let `r` be a rational norm-one point of
  `Wₙ` with σ_v-elliptic component at `v`, and `q` a rational norm-one point of `GLₙ` with
  `BaseChangeNormRelated σ l r q`. Then `q` is regular elliptic at `v`. Write `δ` for the matrix
  of `r` (`rationalWeilGLEquiv`) and `b ∈ GL_n(K)` for that of `q`
  (`mem_rationalNormOneSubgroup_gl_iff`). By `cyclicWeilAdelicMap_rationalWeilGLEquiv` and
  `baseChangeNormRelated_iff`, `δ` and `b` are associated over `K`. `localize_normAssociated`
  shows that the image of `b` in `GL_n(K_v)` is associated with the image of `δ` in `GL_n(E_v)`,
  which is the component of `r` at `v` (`localPointsEquiv_atPlace_rational`). σ_v-ellipticity
  gives a regular elliptic `g₀ ∈ GL_n(K_v)` associated with the same element. By part (1b) of
  `cyclicNormLemma` for the cyclic `K_v`-algebra `E_v`, `g₀` is conjugate to the image of `b`.
  The two therefore have the same characteristic polynomial, the image under `K → K_v` of that
  of `b` (`Matrix.charpoly_units_conj'`, `Matrix.charpoly_map`). It is separable and
  irreducible, and since `K_v` and the completion `FiniteCompletion K v` used by
  `FiniteAdelicGL.localProjection` have the same underlying ring, the component of `q` at `v`
  is regular elliptic.

### Matching with the single premise at `v`

- `BaseChangeBasePlaceOrbitalMatching σ l n v φ¹ f¹ c` is the statement's matching hypothesis,
  with `Φ`, `N` and `ΦG` written out. It is the Library's `BaseChangeOrbitalMatching` with the
  premise "`q` is regular elliptic at `v`" in place of the disjunction. The statement's
  hypothesis is this proposition by definition.
- `exists_baseChangeCentralizerEquiv_of_related_basePlace`: for related rational points `r` and
  `q` with `q` regular elliptic at `v`, the point `q` is regular semisimple
  (`isRegularSemisimple_of_localProjection_rational`), and `exists_baseChangeCentralizerEquiv`
  gives the topological group isomorphism `e` of the `θ`-centralizer of `r` onto the
  centralizer of `q` with `ΦG(e(x)) = y⁻¹ Φ(x) y`, matching rational points. Both centralizers
  are commutative (`centralizer_commutative_of_isRegularSemisimple`, transported along `e`).
- `nonempty_twistedGeometricMeasures_baseChange_basePlace`: such an `r` admits measure data
  for its geometric term (`nonempty_twistedGeometricMeasures_of_commutative`).
- `baseChange_termMatch_basePlace`: under `BaseChangeBasePlaceOrbitalMatching`, at a related
  pair `(r, q)` with `q` regular elliptic at `v`, the twisted and ordinary terms match in both
  directions (`TwistedTermMatchesOrdinaryTerm` and `OrdinaryTermMatchesTwistedTerm`). The
  argument is that of `baseChange_termMatch`. Measure data are transported along `e` and its
  inverse (`exists_twistedGeometricMeasures_map`), and `orbitalMatch_toMonoidHom` turns the
  hypothesis into equality of orbital integrals.

## Proof of `generalLinearBaseChangeBasePlaceTraceComparison`

The private lemma `basePlaceGeometricExpansion_toMonoidHom` restates the geometric side of the
simple twisted trace formula, written with a topological group automorphism `θ`, as
`SimpleTraceGeometricExpansion R θ.toMonoidHom μH f t r`. The two forms are definitionally
equal.

1. **Contributing twisted points.** For a norm-one point `r` of `Wₙ` with
   `φ¹(x⁻¹ r θ(x)) ≠ 0` for some `x`, the component of `r` at `v` is σ_v-elliptic
   (`isSigmaElliptic_atPlace_of_positiveAverage_ne_zero`, from the statement's support
   hypothesis on `φ`).
2. **The two trace formulas.** `generalLinearRationalEllipticTwistedTraceFormula` is applied to
   the `Wₙ` data and `φ₁`, `φ₂`. Its support hypothesis asks that every rational point
   contributing to the twisted side be rationally σ-elliptic. That follows from step 1 and
   `weilGeneralLinearRationalSigmaEllipticity`. The theorem gives `hΘ`, `hΘμ`, integrability
   `hφ`, trace class, and a family `r : Fin m → rationalNormOneSubgroup K Wₙ` of pairwise
   non-twisted-conjugate contributing points that covers every contributing rational point,
   with the geometric expansion of `tr (R(φ) ∘ I_θ)`. `generalLinearSimpleTraceFormula` is
   applied to the `GLₙ` data, `f₁`, `f₂` and `v`. It gives `hf`, trace class and
   `q : Fin m' → rationalNormOneSubgroup K GLₙ`, regular elliptic at `v`, with the corresponding
   properties for `f¹` and `tr R(f)`. These witnesses and the two trace-class assertions are the
   first six components of the conclusion. The trace identity remains.
3. **Bundled expansions.** As in `generalLinearBaseChangeTraceComparison`,
   `bundledGeometricTraceSum` (module `Langlands.TraceFormula.SingleOrbitSimpleTrace`) gives
   `tr (R(φ) ∘ I_θ) = ∑ j, (d j).term φ¹` and `tr R(f) = ∑ k, (d' k).term f¹` for all families
   of measure data `d` at the `r j` and `d'` at the `q k`.
4. **Regularity predicates and measure data.** Let `regG y` say that `y` is regular elliptic at
   `v`, and let `regW x` say that every rational `y` with `BaseChangeNormRelated σ l x y`
   satisfies `regG y`. Each `r j` contributes, so its component at `v` is σ_v-elliptic (step 1),
   and `isRegularElliptic_atPlace_of_baseChangeNormRelated` gives `regW (r j)`. The trace formula
   for `GL_n` gives `regG (q k)`. Measure data exist at `r j` by
   `nonempty_twistedGeometricMeasures_baseChange_basePlace`, applied with a point related to
   `r j` (`exists_baseChangeNormRelated`). At `q k` they exist by
   `nonempty_twistedGeometricMeasures_of_commutative` with
   `generalLinearRegularCentralizerCommutative` (module
   `Langlands.TraceFormula.AdelicRegularCentralizer`).
5. **Matching and vanishing.** At a related pair `(x, y)` with `regW x ∨ regG y`, the point `y`
   satisfies `regG y`, by definition of `regW` in the first case. So
   `baseChange_termMatch_basePlace` gives both term matchings. The statement's vanishing
   hypothesis is `BaseChangeOrbitalVanishing σ l n v f¹`. `baseChange_orbitalIntegral_eq_zero`
   turns it into the vanishing of the orbital integrals of `f¹` at rational `y` with `regG y`
   related to no rational point of `Wₙ`.
6. **Pairing.** `geometricExpansion_eq_mul_of_termPairing_continuousMulEquiv` is applied with
   `RW = rationalNormOneSubgroup K Wₙ`, `RG = rationalNormOneSubgroup K GLₙ`, `θ = Θₙ`, the Haar
   measures, `φ¹`, `f¹`, `c`, the relation `A x y = BaseChangeNormRelated σ l x y`, `regW`,
   `regG`, `r` and `q`. Its hypotheses come from steps 2–5 and from the relation properties
   `exists_baseChangeNormRelated`, `baseChangeNormRelated_of_twistedConj_left`,
   `baseChangeNormRelated_of_conj_right`, `isTwistedConjugate_of_baseChangeNormRelated` and
   `isConjugate_of_baseChangeNormRelated` (module
   `Langlands.TraceFormula.GeneralLinearBaseChangeNormPairing`). Its conclusion is
   `tr (R(φ) ∘ I_θ) = c · tr R(f)`.

The main theorem is elaborated with `maxHeartbeats 24000000` and `maxRecDepth 4000`. It also
sets `backward.isDefEq.respectTransparency.types false`, the option under which the Library
proves `bundledGeometricTraceSum`. The centralizer and matching lemmas use finite raised
heartbeat limits.

## Sources

- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
  (1989), registered `arthur-clozel-1989-base-change`: Chapter 1, §4, formulas (4.4)–(4.6),
  printed pp. 43–44 (comparison of the twisted and untwisted simple trace formulas through the
  norm), and §1, Lemma 1.1, printed p. 3 (the norm on σ-conjugacy classes).
- Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique
  non nulle*, Mém. SMF 124 (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`: II.6.4, printed
  pp. 120–121 (the support condition `c^σ_{v}(φ)` at a place of the base field), and II.6.6,
  printed pp. 122–123 (the trace identity for concordant functions).

The Lean proof follows the route of the statement's page. The local step at `v` (association
passes to `K_v`, and `cyclicNormLemma` (1b) over the cyclic `K_v`-algebra `E_v`) is the
argument outlined in the Markdown of `WeilGeneralLinearRationalSigmaEllipticityStatement`.
