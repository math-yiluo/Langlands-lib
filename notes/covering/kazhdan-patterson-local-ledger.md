# Kazhdan–Patterson covers and local representations

The declarations below were checked in Library commit
`e5356777eb833cea4d39b45eec09629b4e0adae3`. The modules are under
`Langlands/Covering/KazhdanPatterson/`, with namespace
`Langlands.KazhdanPatterson`. Each named statement has type `Prop`.
The theorem names identify the results proved in this snapshot.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), pp. 35–142. The PDF page is the printed page minus 33.
  Literature ID `kazhdan-patterson-1984-metaplectic-forms`. SHA-256
  `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- W. D. Banks, J. Levy and M. R. Sepanski, *Block-compatible metaplectic
  cocycles*, J. Reine Angew. Math. 507 (1999), pp. 131–163. The PDF page
  is the printed page minus 130.
  Literature ID `banks-levy-sepanski-1999-block-compatible`. SHA-256
  `328a218c96be42f879ab31b299e260cff3932ca5cef330ab0eb7046905a5f35e`.
  [DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
- G. Chinta and O. Offen, *A metaplectic Casselman–Shalika formula for
  GL_r*, Amer. J. Math. 135 (2013), pp. 403–441. The PDF page is the
  printed page minus 401 in the edition with a cover page.
  Literature ID `chinta-offen-2013-metaplectic-casselman-shalika`. SHA-256
  `e39d36a3395f14ba6302d7f6d2c65dcb06b9122707ba6ac62622cd8bb96ec6d6`.
  [DOI 10.1353/ajm.2013.0013](https://doi.org/10.1353/ajm.2013.0013)
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), pp. 4363–4371.
  Literature ID `kaplan-szpruch-2023-central-extensions`. SHA-256
  `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
  [DOI 10.1080/00927872.2023.2209647](https://doi.org/10.1080/00927872.2023.2209647)
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group
  over a non-archimedean local field*, Represent. Theory 27 (2023),
  pp. 1041–1087. The PDF page is the printed page minus 1040.
  Literature ID `kaplan-lapid-zou-2023-classification`. SHA-256
  `5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
- P. Mezo, *Metaplectic tensor products for irreducible representations*,
  Pacific J. Math. 215 (2004), pp. 85–96.
  Literature ID `mezo-2004-metaplectic-tensor-product`. SHA-256
  `6c567c12e9b3269041ba9c5b25cbd525528f7a38e156529a9dd0440c5a147be8`.
  [DOI 10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85)
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups.
  II. On irreducible representations of GL(n)*, Ann. Sci. École Norm.
  Sup. (4) 13 (1980), pp. 165–210.
  Literature ID `zelevinsky-1980-induced-ii`. SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  [DOI 10.24033/asens.1379](https://doi.org/10.24033/asens.1379)

## Covering groups

| Source locator | Library declarations and hypotheses |
| --- | --- |
| Kazhdan–Patterson §0.1, pp. 38–43. Banks–Levy–Sepanski §3, p. 146. | `steinbergKPCocycle` forms the normalized cocycle from a central type A Steinberg kernel and its coefficient homomorphism. The diagonal comparison assumes that the supplied coefficient homomorphism sends the simple torus defects to the inverse of the skew symbol. `steinbergKPCocycle_equiv` identifies its extension with `kpPullbackCocycle` along the determinant embedding. In the direct pullback the initial parameter is \(-1\), so the correction has exponent \(c+1\). `steinbergKPCocycle_diagonal` gives the ordered torus product with the parameter-\(c\) determinant factor. |
| Banks–Levy–Sepanski Proposition 4(a)–(c), p. 143, Corollary 9, pp. 154–155, and Theorem 11, pp. 156–157. Kazhdan–Patterson §0.1, p. 41. | `bruhatUnipotentCocycle` proves the unipotent and Bruhat identities of `BruhatUnipotentCocycleStatement`. `blsBlockRestriction` and `blsBlockFormula` prove `BLSBlockRestrictionStatement` and `BLSBlockFormulaStatement` for the preferred Steinberg representatives. These comparisons use a coefficient exponent \(n\) nonzero in \(F\), central kernels, inverse-symbol maps and a skew pairing. Block restriction uses injectivity of the torus-quotient projection at the inserted rank, and the block formula uses it at each block rank. |
| Kazhdan–Patterson §0.1, p. 43, determinant padding. | `paddedKPCocycle` proves `PaddedKPCocycleStatement` for positive general linear rank, with the torus-quotient injectivity hypothesis at the original rank. The padding exponents satisfy \(\sum_i t_i=-1\) and \(c\equiv -1+\sum_{i<j}t_i t_j\pmod n\). |
| Kazhdan–Patterson §0.1, pp. 42–43, local topology and unipotent splitting. | `nonarchimedeanKPSplitData` pulls back the topology from a supplied open special-linear splitting. `glUpperUnipotentSplitting` and `blockUnipotentSplitting` give the algebraic lifts with uniqueness when the coefficient exponent is nonzero in the field. `continuous_glUpperUnipotentSplitting` and `continuous_blockUnipotentSplitting` prove continuity for the cover topology. |
| Kazhdan–Patterson §0.3, Proposition 0.3.1, pp. 55–56. | `torusCoverEquiv` identifies the ambient diagonal preimage with the torus cocycle extension. `torusCommutatorPairing` is the ratio of the two opposite cocycle values. `maximal_isTorusIsotropic_scalarPiSubgroup` proves maximal isotropy of the scalar times coordinate subgroup. In its tests, \(\Gamma_1\) is its own orthogonal for the skew pairing \(H\), and \(\Gamma_2=\{\gamma\in U : H(\gamma,\Gamma_1)^m=1\}\cap\{\gamma\in U : H(\gamma,\Gamma_2)^{rm}=1\}\), where \(U\) denotes the ambient group and \(m=r-1+2rc\). The preimage of this isotropic subgroup is maximal abelian in the torus cover. |
| Banks–Levy–Sepanski §3, Theorem 11, pp. 156–157, including the mixed-block formula (8), p. 156. | `ambientCrossBlockCommutator` and `ambientCrossBlockCommute_iff` give the central factor \(H(\det g,\det h)^{2c+1}\) and the criterion for distinct blocks to commute in the ambient cover. The exponent hypothesis kills the ratio character on transvections. In particular either block may be restricted to the determinant-power subgroup. |
| Chinta–Offen §2.1, Lemma 1, pp. 410–411. | `cover_mem_center_iff_scalar_power` gives the scalar center criterion with exponent \(r-1+2rc\), under the actual diagonal cocycle law and the Hilbert radical condition. `cover_mem_center_iff_scalarCenterExponent` gives the equivalent exponent \(n/\gcd(n,r-1+2rc)\) on the power subgroup when the field contains a primitive \(n\)-th root of unity. |
| Kazhdan–Patterson §0.1, pp. 41–42, real and complex cases. | `realSpinKPCocycle` and `realSpinKPTopology` use the actual topological spin double cover of the real special linear group. `realSpinKPCocycle_eq_pushout` identifies its pullback with the Steinberg pushout for the indicated kernel coefficient. `complexCoverEquiv` identifies the complex cocycle extension with the topological product with \(\mu_n(\mathbb C)\). |
| Kazhdan–Patterson §0.2, pp. 49–51. | `adelicKPCocycleData` uses compatible arbitrary special-linear and general linear levels, level-normalized special-linear cocycles and supplied pairings trivial on level determinants. The comparison with §0.2 takes the completions of one global field with the roots of unity identified, the matching local Hilbert-symbol extensions, and the integral levels with canonical lifts at almost every place. `steinbergAdelicRationalLift` uses cofinite level membership on root generators, local lifts over the field maps, injectivity of the torus-quotient projection and the product-one identity on rational defects. `adelicKPRationalLift` uses a homomorphic lift along the determinant embedding of the rational diagonal and the product-one identity for the determinant pairings on rational elements. |

### Source conventions for the pullback and the orthogonality tests

Kaplan–Lapid–Zou §4.1, p. 1061 (PDF p. 21), describes
\(\sigma^{(0)}\) as the direct pullback with the inverse Hilbert
Steinberg symbol. Lemma 4.1(1)–(2) and (4.3a) on p. 1062 (PDF p. 22)
use the determinant-corrected \(c=0\) normalization of
Banks–Levy–Sepanski §3, p. 146 (PDF p. 16). In rank one those formulas
give \(\sigma^{(0)}=1\), and the ordered mixed-block exponent is \(1\).
`kpPullbackCocycle` follows the formulas, with the exponent \(c+1\) on
the determinant pairing multiplying the direct pullback. The embedding
in Kaplan–Lapid–Zou puts \(\det(g)^{-1}\) at the upper left. The
Banks–Levy–Sepanski and Library embedding puts it at the lower right.
The two embeddings are conjugate by a determinant-one signed permutation
matrix, giving equivalent pullbacks of the central extension.

The test \(H(\gamma,\Gamma_i)^k=1\) means that \(H(\gamma,\delta)^k=1\)
for every \(\delta\in\Gamma_i\). In Proposition 0.3.1 both sets defining \(\Gamma_2\) on p. 55 (PDF p. 22)
range over the ambient group \(\Gamma\). The proof's concluding
membership display on p. 56 (PDF p. 23) has \(\gamma\in\Gamma_2\) in the
second set. Its previous computation establishes the second power test
for \(\Delta\), so the conclusion uses the ambient test on p. 55, as in
`maximal_isTorusIsotropic_scalarPiSubgroup`. The ambient quantifier is
essential. For the pairing \(H(x,y)=(-1)^{\langle x,y\rangle}\) on a
four-dimensional symplectic space over \(\mathbb F_2\), take \(r=3\),
\(c=0\), a Lagrangian plane \(\Gamma_1\), and a three-dimensional
\(\Gamma_2\) containing it. The power tests with exponents \(2\) and
\(6\) are automatic, so the narrower quantifier would allow this
\(\Gamma_2\). Since \(\Gamma_1\subset\Gamma_2\), a scalar outside
\(\Gamma_2\) gives a tuple outside the proposed subgroup. Its commutator
with every tuple is trivial, so adjoining it gives a larger isotropic
subgroup.

## Genuine local representations

| Source locator | Library declarations and hypotheses |
| --- | --- |
| Kaplan–Szpruch §3, pp. 4367–4369, and Kaplan–Lapid–Zou §5.1, p. 1067. | `KPGenuineSmoothRep` and `KPGenuineLeviSmoothRep` impose the fixed faithful coefficient character. `kpNormalizedInduction` and `kpNormalizedJacquet` act on the actual covered Levi, with the half modulus and its inverse. |
| Mezo §4, pp. 88–94, (4), Lemmas 4.2 and 4.4 and Corollary 4.5. Kaplan–Lapid–Zou Remark 4.8 and (4.7)–(4.8), pp. 1065–1066. | `kpMetaplecticTensorProduct` proves `KPMetaplecticTensorProductStatement`. It uses the concrete parameter-\(c\) Kazhdan–Patterson cocycle over a nonarchimedean local field containing a primitive \(n\)-th root of unity, a nonempty block shape, a supplied block-to-ambient cocycle-extension map and supplied open splittings of the ambient and twisted block covers. Fix irreducible genuine smooth block representations for the same faithful coefficient character. A product exists precisely when the prescribed ambient central character agrees with the scalar action of the restricted tensor product on the intersection of the ambient center and the determinant-power subgroup of the covered Levi. Any two products for the fixed block representations and fixed compatible character are isomorphic. |
| Kaplan–Lapid–Zou Proposition 5.6, pp. 1070–1071. | `KPCuspidalSupportStatement` states existence and uniqueness up to association and the equivalent support tests. The common constituent condition uses subquotients. Its parabolic family uses arbitrary standard Levi subgroups of locally split central cocycle covers with the stated coefficient exponent. |
| Kazhdan–Patterson §I.1, pp. 57–59, and §I.2, p. 62 for the root character and p. 71 for exceptionality. | `kpGenuinePrincipalSeries` forms the torus induction and then normalized Borel induction. `kpTorusPowerSection` and `kpRootPowerCharacter` evaluate the central restriction on the normalized section of the \(n\)-th powers. `IsKPExceptionalCharacter` tests the positive simple roots against \(|\cdot|_F\). |
| Kazhdan–Patterson Proposition I.2.2, pp. 61–62. | `kpPrincipalSeriesHom` proves `KPPrincipalSeriesHomStatement` using the regularity of the first torus central character, with rank one exactly at Weyl-related central characters. |
| Kazhdan–Patterson Corollary I.2.8, p. 71. | `KPPrincipalSeriesIrreducibilityStatement` states the sufficient criterion that all positive-root characters differ from \(|\cdot|_F\) and \(|\cdot|_F^{-1}\), on the concrete parameter-\(c\) cocycle. |
| Kazhdan–Patterson Lemma I.3.2, p. 75. | `kpWhittakerDimension` proves `KPWhittakerDimensionStatement`. The Whittaker space on the principal series and the inducing representation of the covered torus both have dimension given by the index of the maximal commutative inducing subgroup. |

## Segments and multisegments

The Kaplan–Lapid–Zou representation statements below use the concrete
Kazhdan–Patterson family in every rank, a primitive \(n\)-th root of unity,
central Steinberg kernels with the supplied inverse-symbol coefficient
maps, the parameter \(c\), the faithful coefficient character and open
local splittings. A segment base is irreducible genuine with vanishing
proper standard Jacquet modules. The comparison of segments uses
isomorphism classes of their cuspidal members. In
`KPTwoCuspidalProductStatement`, `KPSegmentSocleHeadStatement`, the
ordered product clause of `KPSegmentContragredientStatement` and
`KPTwoSegmentProductStatement`, the assertions about a given ordered
product use supplied block-to-ambient comparisons and metaplectic
tensor-product witnesses. `KPSegmentJacquetStatement` gives tensor-product
formulas for actual Jacquet modules, relative to the comparisons for the
cuts. `KPSegmentEssentialSquareIntegrabilityStatement` takes the
cosocle realization as an input. `KPMultisegmentClassificationStatement`
includes existence of the products at compatible ambient central character.

| Kaplan–Lapid–Zou locator | Library declaration |
| --- | --- |
| Definition 4.2 and Remark 4.4, pp. 1063–1064. | `IsKPWeaklyEquivalent` uses determinant twists trivial on the determinant-power subgroup. |
| Proposition 6.10 and §7.1, pp. 1081–1082. | `KPTwoCuspidalProductStatement` states the irreducibility clauses for two cuspidal factors and the two opposed exceptional exponents for a family of self-products. `IsKPReducibilityExponent` records the resulting positive step used in a segment. |
| Definition 7.1 and Proposition 7.2, p. 1082. | `KPCuspidalSegment` specifies the integer interval on the cuspidal line. `KPSegmentSocleHeadStatement` states the irreducible multiplicity-one socle and cosocle. `KPSegmentJacquetStatement` gives their ordered cuts. `KPSegmentContragredientStatement` and `KPSegmentEssentialSquareIntegrabilityStatement` give the dual segment and essential square-integrability of the cosocle. |
| Definition 7.3 and following paragraphs, pp. 1082–1083. | `KPCuspidalSegment.IsLinked` and `Precedes` use the actual segment supports. `IsWeaklyLinked` and `WeaklyPrecedes` allow weakly equivalent representatives as in Definition 7.3. |
| Proposition 7.4, p. 1083. | `KPTwoSegmentProductStatement` states length two for weakly linked pairs and irreducibility when weak linkage fails. The ordered socle and cosocle formulas take the union and intersection after choosing a weakly equivalent first segment that precedes the second. The constituent products use compatible central characters. |
| §7.2 and Theorem 7.5, pp. 1083–1084. | `KPMultisegmentClassificationStatement` states permitted ordering, multiplicity, isomorphism, exhaustion and classification up to weak equivalence for the products of segment socles and cosocles. `KPMultisegmentContragredientStatement` gives duality in both classifications. |

For \(n=1\), `orderOneCoverEquiv` identifies the cover with the linear
matrix group, and `isKPWeaklyEquivalent_one_iff` reduces weak equivalence
to isomorphism. The comparison statements are
`OrderOneParabolicFunctorsStatement`, `OrderOneProductStatement`,
`OrderOneSegmentStatement` and `OrderOneMultisegmentStatement`. They use
the linear normalized functors and products, and compare the degree-one
cuspidal-line step, segment representations and ordered constituents with
Zelevinsky §1.11, p. 175, §3.1, p. 180, Theorem 6.1, p. 188, and §9.1,
p. 197. The comparison of constituents retains the prescribed scalar
central character.
