# Global matching of orbital integrals for cyclic base change of `GL_n`

`Langlands.TraceFormula.generalLinearBaseChangeGlobalMatching` proves
`Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingStatement.{u}`. It gives
matching of the averaged orbital integrals at rational norm pairs and vanishing of
the averaged ordinary orbital integral at rational elements outside the norm image,
with the regular ellipticity conditions of the statement.
[Statement](GeneralLinearBaseChangeGlobalMatchingStatement.md)

## Normalization and support

The Weil restriction of the general linear group is affine over the base
field, and its structural morphism is locally of finite type. The proof uses
these two facts as local instances for the adelic groups and their measures.

`weilHaarFactors` and `glHaarFactors` transport the prescribed Haar measures at `S`
and normalize the measures outside `S` to give the integral subgroups volume one.
The scalars `κW = NE.scalar` and `κG = NF.scalar` compare full ambient Haar with
these products. Each scalar is positive and works for every finite enlargement of
`S`. Thus the proof can choose \(c=(\kappa_W/\kappa_G)\ell^{-|I|}\) before the tests,
rational points and centralizer measures are specified. Here `l` is the cyclic
degree and `I` indexes the coordinates of the positive center.
[Haar factors](GeneralLinearBaseChangeHaarData.md)
[Independence of the finite enlargement](AdelicHaarNormalization.md)

`generalLinearIntegralFamilyTopology` supplies uniform integrality for the Weil
family and openness of the subgroups defined by the unit conditions. Together
with `isUniformlyIntegral_glIntegralFamily` and compactness of the local units,
this gives continuity and compact support of the two adelic tests by
`continuous_of_isAdelicFactorization` and `hasCompactSupport_of_isAdelicFactorization`.
The coordinate measures give local concordance at `S` by hypothesis and
`unitConcordance_of_haarFactors` applies the fundamental-lemma hypothesis outside
`S`. [Integral family topology](GeneralLinearIntegralFamilyTopologyProof.md)
[Ordinary integral family](GeneralLinearBaseChangeLocal.md)
[Support of factored tests](AdelicFactorizationTopology.md)
[Unit concordance](GeneralLinearBaseChangeUnitMatching.md)

## Rational norm pairs

`weilAdelicMap_norm` and `normAssociation_of_relation` identify the relation in the
statement with matrix norm association. The regular ellipticity at the given
finite place descends to the rational ordinary matrix. The resulting norm-one
orbits are closed by `isClosed_weil_twistedOrbit` and `isClosed_gl_normOneOrbit`.
`adelicNormPairLocalData_of_rational` uses `generalLinearWeilAdelicLocalization`
to transport the relation to every local coefficient algebra. The regular
semisimple local matrix centralizers correspond by conjugation by the localized
matrix `y`. [Rational norm relations and closed orbits](GeneralLinearBaseChangeRationalData.md)
[Localizing Weil points](GeneralLinearWeilAdelicLocalizationProof.md)
[Local matching](GeneralLinearBaseChangeLocalMatching.md)

The matching branch uses the underlying monoid homomorphism of the continuous
norm-one automorphism `θ`. Both presentations of `θ` give the same action on
norm-one points in the twisted centralizer and orbital integral.

`averagedOrbitalIntegral_matching` extends the norm-one centralizer measures by
their respective positive Haar factors `αW` and `αG`. The ambient products use
`map_normalizedPositiveHaarMeasure_prod`. The compatible full quotient measures
are the images of the norm-one quotients by `isCompatible_fullFactor`.
If `αW = s • αG`, `map_fullNormCentralizerEquiv` shows that the pushforward
of the full twisted centralizer measure is `s` times the full ordinary
centralizer measure. The isomorphism induces the local centralizer comparison
under projection to each place.
[Positive Haar decomposition](../Global/AdelicSplitCenterHaar.md)
[Quotients of the full groups](FullFactorTwistedOrbital.md)
[Full centralizer comparison](GeneralLinearBaseChangeCentralizers.md)

`exists_goodPlaces_coset` enlarges `S` by finitely many places so that outside
the enlargement both unit coset conditions hold and the local centralizer map
identifies the integral subgroups. Integral cyclic bases give the ordinary
coset condition, and the equality of unit orbital integrals gives the twisted
condition. The same enlargement works for every positive translation, whose
finite components are identity. At `S`, `exists_positiveTranslate_localFactors`
uses scalar translation of concordance to translate the twisted test by `a`
and the ordinary test by `a^l`.
[Good places of a rational pair](GeneralLinearBaseChangeUnitMatching.md)
[Scalar translation](../BaseChange/ConcordantScalarTranslate.md)

`fullOrbitalIntegral_matching` splits each adelic test into the factors at the
enlarged set and one unit indicator on its complement. To compare centralizer
masses, it uses boxes with corresponding compact identity neighborhoods at the
finitely many places and integral centralizer subgroups on the complement.
Under the full centralizer isomorphism these boxes correspond and their masses
are in ratio `s`. `splitOrbital_matching` combines this relation with
`IsCompatible.smul_eq_smul` for the compatible quotient measures.
`piOrbitalProductConclusion_holds` gives the quotient product on `Fin m` and
the masses of centralizer boxes by induction from `twistedOrbitalIntegral_product`.
On the complement, `twistedOrbitalIntegral_unit_of_coset` gives the unit-indicator
orbital integral from the mass of the compact open subgroup and the mass of
its intersection with the centralizer. The converse
`coset_of_twistedOrbitalIntegral_unit` gives the implication used in
`isTwistedCosetCondition_of_unit_matching`.
[Full orbital matching](GeneralLinearBaseChangeFullMatching.md)
[Finite product comparison](SplitOrbitalMatching.md)
[Binary orbital product](TwistedOrbitalProduct.md)
[Finite orbital product](PiTwistedOrbitalProduct.md)
[Quotient scaling](../Analysis/Local/QuotientCompatibleScaling.md)
[Unit-indicator formulas](UnitTwistedOrbitalCoset.md)
[Transfer of the coset condition](UnitCosetTransfer.md)

Writing `OW(a)` and `OG(a)` for the norm-one orbital integrals of the respective
translated tests, this gives \(s\kappa_G\,\mathrm{OW}(a)=
\kappa_W\,\mathrm{OG}(a^\ell)\). The closed orbit embeddings and compact support
give integrability for `twistedOrbitalIntegral_average_fullFactor`. Fubini
integrates the two families against `αW` and `αG`, respectively. The relation
`αW = s • αG` cancels the centralizer factor `s`, and `integral_comp_pow_haar`
contributes \(\ell^{-|I|}\) in logarithmic coordinates on the positive center.
[Averaged matching](GeneralLinearBaseChangeAverageMatching.md)
[Power substitution](PositivePowerMeasure.md)

## Off-norm vanishing

The ordinary orbital integral in this branch uses the identity twist on the
base norm-one group.

`exists_relation_of_isNorm` would turn a rational matrix norm witness into the
rational norm-one witness excluded by the statement. The contrapositive of
`generalLinearLocalGlobalNorm` therefore gives a place at which the ordinary
rational matrix lies outside the local norm image. Every ordinary positive
translate has the form `a^l` for some `a` by `powHomeomorph`. The translated
local tests at `S` and the unit tests outside `S` are concordant, so the
vanishing clause of concordance applies at the chosen place for every slice.
`adelicOrbitalIntegral_eq_zero_of_place_offNorm` splits off that place and uses
`twistedOrbitalIntegral_product_of_prescribedHaar` to obtain vanishing on the
full group. The full quotient comparison gives vanishing on the norm-one
slice, and Fubini yields `averagedOrbitalIntegral_eq_zero_of_not_rationalNorm`.
[Local-global norms](GeneralLinearLocalGlobalNormProof.md)
[Single-place vanishing](AdelicOffNormAtPlace.md)
[Averaged vanishing](GeneralLinearBaseChangeOffNorm.md)

## Sources

- Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula* (1989), I.1, Lemma 1.2 (printed pp. 4–6), and I.4,
  Proposition 4.9 and formulas (4.4)–(4.6) (printed pp. 42–44). These give the
  local-global norm criterion, the unit transfer used as a hypothesis here,
  and the orbital product comparison with Tamagawa measures. Source ID
  `arthur-clozel-1989-base-change`, retained PDF SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- Henniart and Lemaire, *Changement de base et induction automorphe pour
  \(GL_n\) en caractéristique non nulle* (2011), I.2.5 (printed p. 17) and
  II.6.2–II.6.6 (printed pp. 118–123). These give concordance with associated
  centralizer measures and the product comparison over a function field.
  The number field proof here uses the Library's positive-center averages
  and computes the ambient Haar ratio and power substitution explicitly.
  Source ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  retained PDF SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- Getz and Hahn, *An Introduction to Automorphic Representations* (2024),
  Proposition 2.3.1 (printed p. 57), Lemma 17.8.3 and equation (17.55)
  (printed pp. 463–464). These give the restricted product topology and the
  finite enlargement argument for orbital products. Source ID
  `getz-hahn-2024-automorphic-representations`, retained PDF SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
