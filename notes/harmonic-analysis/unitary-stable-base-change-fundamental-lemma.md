# Regular stable base change for unramified unitary groups

The programme starts with the hyperspecial units for the quadratic unitary twist. The spherical
case then uses regular elementary functions, separation of their traces, and a comparison of
simple trace formulas on an anisotropic inner form. It treats cyclic base change of arbitrary
degree for similitudes. The targets throughout are regular semisimple elements, including the
nonelliptic ones.

## Instances and consumers

The Library descriptions below are at `e401dc9c70f11d4abffb769a05f29d120ffff05b`.
In this note, the unitary chart module is
`Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma` in namespace
`Langlands.Shimura.UnitaryFundamentalLemma`. It defines `UnitaryStableMatching`,
`UnitarySphericalFundamentalLemma`, `UnitaryUnitFundamentalLemma`, and the separate Satake-map
proposition `UnitarySphericalBaseChangeExistence`. For a `CentralSimpleUnitaryData E K A n`,
a rational prime \(p\) unramified in \(K\), and an `UnramifiedChart`, the groups are
`UnitaryPoints p D` and `LinearPoints K n p`, the latter the product of \(\mathrm{GL}_n(K_w)\)
over \(w\mid p\). The twist is \(x\mapsto\theta(x)^{-1}\), induced by the adjoint
anti-involution \(\theta\).

The similitude chart module `Langlands.Shimura.Unitary.KottwitzSphericalFundamentalLemma`
in namespace `Langlands.Shimura.KottwitzLocal` defines `SimilitudeSphericalFundamentalLemma`,
`SimilitudeUnitFundamentalLemma`, and `SimilitudeSphericalFundamentalLemmaImpliesKottwitz`.
An `UnramifiedExtensionDatum` supplies an unramified extension of \(\mathbb Q_p\) of degree
\(l\), a generator, and the extended chart of the similitude group. Both modules state their
matching identities for every semisimple element, with centralizer models and Kottwitz signs.
The pin contains these identities and the existence and implication propositions as statements.
On the regular locus the centralizers are tori and the signs are \(+1\)
(Kottwitz 1983, pp. 296–297). The passage to singular semisimple elements would require
separate work on germs (Clozel 1990, §7, pp. 297–301).

| Consumer | Group and cyclic degree | Local input on the regular semisimple locus |
|---|---|---|
| `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.ClozelUnitaryDescentStatement` in `Langlands.Shimura.PEL.RightFrame.HarrisClozelUnitaryDescentStatement` | Unitary group at a place of \(E\), degree two, with the adjoint-inverse twist. At relative split places the two factors are exchanged. | Matching of the hyperspecial units at almost all nonsplit places for the geometric comparison of the division group with the twisted general linear group. The local base change clause uses the spherical algebra with the same twist. The geometric comparison uses only units at regular norms. |
| `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CMHarrisKottwitzLefschetzGeometricSideStatement` in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides` | Unitary similitudes at a good rational prime \(p\), with a common multiplier, over the unramified extension used for Frobenius power \(j\). Its degree is the reflex local degree times \(j\). | Spherical matching for the test function \(\phi_j\) and its Satake image on the regular locus. The target's input `Langlands.Shimura.KottwitzLocal.StableOrbitalMatchingIdentity`, in `Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching`, has the full semisimple signature. The programme supplies its regular specialization. |

## The unit case

U2–U5 use `Langlands.BaseChange.Unitary`. U1, the chart conclusion of U5, U6, and U7 use
`Langlands.Shimura.UnitaryFundamentalLemma` in `Langlands/Shimura/Unitary/`. All seven items
below are planned. Both chart statements range over every prime unramified in the CM field.
Kottwitz's unit theorem includes residue characteristic \(2\) (1986, pp. 237 and 240).
An input from the Library is identified by its declaration and module.

### U1. Regular forms on the charts

**Statement form.** In `UnitaryRegularFundamentalLemma.lean`, plan
`IsUnitaryRegularSemisimple`, `UnitaryRegularStableMatching`,
`UnitaryRegularSphericalFundamentalLemma`, and `UnitaryRegularUnitFundamentalLemma`.
Require separable characteristic polynomials in every chart component. State existence of
finite sets of class representatives, integrability of the ordinary and twisted orbit functions,
equality of their stable sums with all signs \(+1\), and the vanishing clause off the norms.
Use associated centralizer Haar measures and omit the semisimple centralizer model parameters.
The spherical form uses the Satake map and the unit form specializes to the two units.

**Inputs and source.** Use `Langlands.Shimura.UnitaryFundamentalLemma.IsUnitarySemisimple`,
`Langlands.Shimura.UnitaryFundamentalLemma.IsUnitaryStablyConjugate`,
`Langlands.Shimura.UnitaryFundamentalLemma.IsUnitaryNormOf`,
`Langlands.Shimura.UnitaryFundamentalLemma.UnitaryStableMatching`, and
`Langlands.Shimura.UnitaryFundamentalLemma.UnitarySphericalBaseChange` in the unitary chart module.
Use `Langlands.Shimura.KottwitzLocal.ConjugacyRepresentatives` in
`Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching`.
See Kottwitz 1986, pp. 238–239, and Clozel 1990, Theorem 1.1, p. 256.

**Use and residue characteristic.** This is the target for Clozel's descent and U7.
Separable characteristic polynomial is imposed over the local fields, with residue
characteristic \(2\) included.

### U2. Local datum and regular unit identity

**Statement form.** In `UnramifiedUnitaryDatum.lean` and
`RegularUnitFundamentalLemmaStatement.lean`, plan `UnramifiedUnitaryDatum` and
`UnramifiedUnitaryRegularUnitFundamentalLemma`. Take a finite product of matrix algebras
over \(p\)-adic fields with an adjoint anti-involution \(\theta\) and a compatible
product order. Each field factor fixed by the involution is unramified quadratic over
its fixed field. Use the standard integral matrix order \(M_n(\mathcal O_M)\) in
the coordinates of the standard Hermitian form there. On an exchanged pair use the
standard integral matrix order in one coordinate and its adjoint image in the other,
so both are standard in the paired coordinates. This specifies a \(\theta\)-stable
order. Let \(H\) be the unit group, \(\vartheta(x)=\theta(x)^{-1}\),
\(G=H^\vartheta\), \(K_H\) the units of this order, and \(K_G=K_H^\vartheta\).
In U5 both levels come from one Frobenius-stable integral subgroup, as required by
Kottwitz 1986, p. 240, condition (a).

For regular semisimple \(\gamma\in G\), require finiteness of both the \(G\)-classes in
its \(H\)-conjugacy class and the \(\vartheta\)-twisted \(H\)-classes of \(\delta\) with
\(\delta\vartheta(\delta)\) in that \(H\)-class. Require quotient-measure integrability for
both unit orbit functions and equality of the sums of their orbital integrals. Take
centralizer measures transported from a single Haar measure on \(G_\gamma\) by conjugation
in \(H\), after aligning each twisted norm with \(\gamma\). At regular elements the
\(H\)-conjugacy relation on \(G\) agrees with stable conjugacy. The norm equation in the
commutative centralizer algebra is the Hilbert 90 equation
\(\gamma=\delta/\theta(\delta)\), so the non-norm clause in this quadratic instance is empty.

**Inputs and source.** Use `Langlands.TraceFormula.twistedCentralizer`,
`Langlands.TraceFormula.twistedOrbitFunction` and `Langlands.TraceFormula.twistedOrbitalIntegral`
in `Langlands.TraceFormula.TwistedOrbital`,
`Langlands.BaseChange.RegularOrbitalMeasures` in `Langlands.BaseChange.RegularOrbitalProfiles`,
and `Langlands.GaloisCohomology.isZero_groupCohomology_one_unitsModule` in
`Langlands.GaloisCohomology.Field.Hilbert90`. Kottwitz 1986, pp. 237–244, supplies unit
matching and compatible geometric measures. U2 adds explicit finiteness and integrability
clauses for the sums and orbit functions. U5 gives the corresponding arguments. U6 identifies
the particular chart tangent-volume measures with the conjugation transports.

**Use and residue characteristic.** U5 proves this local input to U7. The unramified
quadratic and exchanged factors include residue characteristic \(2\).

### U3. Fixed-point correspondence and orbital masses

**Statement form.** In `KottwitzFixedPoint.lean`, plan `kottwitzFixedPointCorrespondence`,
`fixedCosets_eq`, and `kottwitzUnitOrbitalIntegral_eq`. For a group with automorphism \(\sigma\),
its \(\sigma\)- and \(\sigma^l\)-fixed groups, and a subgroup \(K_L\), use Kottwitz's conditions
(a) \(\sigma(K_L)=K_L\), (b) surjectivity of \(k\mapsto k^{-1}\sigma(k)\) on \(K_L\), and
(c) surjectivity for \(\sigma^l\). Identify the fixed cosets in the large quotient with the
cosets from the fixed groups. For each cyclic degree \(l\) and generator given by a power
of \(\sigma\) prime to \(l\), state the correspondence on conjugacy classes with fixed
cosets, the conjugation isomorphism of their centralizers, and the equality of fixed-coset
masses. The mass of a centralizer orbit of a fixed coset is the reciprocal of the Haar mass
of its stabilizer, with unit volume for each level subgroup. The equality can be formulated
for nonnegative extended sums before asserting integrability.

**Inputs and source.** Use `Langlands.GroupTheory.LangSurjective` and
`Langlands.GroupTheory.exists_fixed_in_orbit_of_quotient_lang` in
`Langlands.GroupTheory.LangFixedOrbit`, and the twisted orbital integral interface in
`Langlands.TraceFormula.TwistedOrbital`. Kottwitz 1986, pp. 240–243, gives the coset formula,
the correspondence, and the conjugation of centralizers.

**Use and residue characteristic.** This is the fixed-coset step in U5 and in the
arbitrary-degree similitude unit case. The conditions are group theoretic and apply at \(2\).

### U4. Integral Lang surjectivity

**Statement form.** In `LangSurjectivity.lean`, plan `langSurjective_generalLinear`,
`langSurjective_hermitianTwist`, `langSurjective_integralPoints`,
`langSurjective_exchange`, `langSurjective_pi`, and
`fixedPoints_arithmeticFrobenius_pow`. Over the integers of the completed maximal
unramified extension, lift the Lang surjectivity on geometric points of the smooth
connected special fibre through the congruence quotients. Include arithmetic Frobenius
and its positive powers, the Hermitian Frobenius with adjoint-inverse factor, an
exchanged pair, and finite products. Identify the fixed ring of the \(l\)-th arithmetic
Frobenius power with the integers of the degree-\(l\) unramified extension.

**Inputs and source.** Use `Langlands.GroupScheme.langSurjective_descentBasePoint` in
`Langlands.GroupScheme.Rational.LangFixedOrbit` for the special fibre. Lang 1956,
the corollary to Theorem 1, p. 557, is the finite-field input. Kottwitz 1986, p. 240,
invokes Greenberg 1963, pp. 256–266, for integral Lang surjectivity. The planned lift uses
smooth reduction, the additive Lang equations on the successive kernels, and completeness.
Greenberg 1961, §4, p. 643, gives the finite-level realization of groups over local rings.

**Use and residue characteristic.** U5 uses this for conditions (b) and (c) of U3.
The special-fibre descent and congruence lifting apply to smooth unramified models at \(2\).

### U5. The local and chart unit theorems

**Statement form.** Prove U2 as `unramifiedUnitaryRegularUnitFundamentalLemma`
in `Langlands.BaseChange.Unitary.RegularUnitFundamentalLemma` and conclude
`unitaryRegularUnitFundamentalLemma` in `Langlands.Shimura.Unitary.UnitaryChartRegularUnitReduction`
by U7.

1. **Construct the large groups.** For a factor fixed by the involution, let \(L\) be the
   completed maximal unramified extension of its fixed field. Use \(\mathrm{GL}_n(L)\)
   with its integral subgroup and
   \(\sigma(g)=J\,{}^t(\mathrm{Fr}\,g)^{-1}J^{-1}\), where \(J\) is the standard
   antidiagonal matrix and \(\mathrm{Fr}\) is arithmetic Frobenius. For an exchanged pair
   use \(\mathrm{GL}_n(L)^2\) with the product integral subgroup and
   \(\sigma(g_1,g_2)=(\iota(g_2),\iota^{-1}(\mathrm{Fr}\,g_1))\), where
   \(\iota(g)=J\,{}^tg^{-1}J^{-1}\). Frobenius preserves the integral subgroup and
   \(\iota\) identifies the paired integral subgroups. The \(\sigma^2\)- and
   \(\sigma\)-fixed points in the large group give \(H\) and \(G\). In the large
   integral subgroup they give the levels \(K_H\) and \(K_G\) of U2. Apply U4 to
   the two Lang maps, and take products to obtain U3 with \(l=2\).
2. **Compare the supported classes.** Apply U3 to the classes with fixed cosets. Carry along
   the conjugator \(c\) in the large group, the centralizer isomorphism it gives, and the
   equality of the two reciprocal stabilizer sums.
3. **Identify the stable fibre and its measures.** Use equal separable characteristic
   polynomials to descend the matching of \(\gamma\) and the twisted norm to conjugacy in
   \(H\). Compare \(c\) with this \(H\)-conjugator. Their discrepancy lies in the
   commutative centralizer over the large field, and their actions on the matched tori
   agree. This identifies the orbital measures of U3 with the transport prescription in U2.
4. **Count classes.** In the regular étale centralizer \(C\) with restricted involution,
   write \(C^+\) for its fixed algebra. On the ordinary side use the norm classes of the
   Gram parameters \((C^+)^\times/N_{C/C^+}(C^\times)\), retaining parameters giving
   the prescribed Hermitian space. On the twisted side use the same quotient with a
   reference norm lift. Use valuations and the openness of squares in the relevant
   \(p\)-adic fields to obtain finiteness, including for ramified field factors of \(C\).
   Exchanged factors give split norm maps.
5. **Establish integrability and sum.** On the ordinary side a fixed coset amounts to a
   \(\gamma\)-stable lattice, self-dual in the unitary factors. Compare the order generated
   by \(\gamma,\gamma^{-1}\) with the maximal order of the étale algebra. The conductor
   bounds the lattice representatives up to \(C^\times\). Within such an orbit use the
   fixed units of its multiplier order modulo norms to bound the self-dual representatives up
   to \(G_\gamma\). Exchanged factors use the ordinary lattice bound and the dual lattice
   in the other factor. Thus there are finitely many centralizer orbits of fixed cosets
   with compact open stabilizers. Transfer the finiteness to the twisted side by step 2.
   The coset formulas now give finite quotient integrals, and each orbit function without
   a fixed coset contributes zero.

**Inputs and source.** Besides U3 and U4, use
`Langlands.Shimura.AlgebraInvolution.isTwistedConjugate_fixedUnit_mul_iff` and
`Langlands.Shimura.AlgebraInvolution.twistedCentralizer_eq_unitaryCentralizer_of_norm_mem_unitary`
in `Langlands.Shimura.Unitary.UnitaryTwistedNorm`.
Use `Langlands.matrixCharpolyFiniteConjugacy` in
`Langlands.LinearAlgebra.MatrixCharpolyConjugacyProof`,
`Langlands.TraceFormula.twistedCentralizerConj` and
`Langlands.TraceFormula.twistedOrbitalIntegral_twistedQuotientConj` in
`Langlands.TraceFormula.TwistedOrbitalConjugation`. Kottwitz 1986, pp. 240–244, supplies
steps 1–3 via the fixed-point theorem and the geometric measure comparison. The explicit
class and lattice bounds in steps 4–5 establish the finiteness and integrability requirements
of U2. The norm-class description is the torus description of stable classes in étale
coordinates (Kottwitz 1986, pp. 244–245).

**Use and residue characteristic.** The chart conclusion supplies the first local input to
Clozel's descent. Use sufficiently deep unit subgroups for the square-class bounds at \(2\).
The argument permits inseparability of the reduction of the characteristic polynomial.

### U6. Associated Haar measures on the regular chart

**Statement form.** In `UnitaryChartAssociatedMeasures.lean`, plan
`associatedUnitaryHaar_unique`, `associatedLinearHaar_unique`, and
`exists_transportedHaar_of_regular`. For a given `UnitaryTangentVolume`, identify the
measures satisfying `AssociatedUnitaryHaar` and `AssociatedLinearHaar` with the transports
of one centralizer Haar measure. Require existence of the transported family and uniqueness
on each centralizer for the specified volume. Compare the conjugation maps on regular
centralizer tangent spaces and the corresponding Cayley boxes.

**Inputs and source.** Use the predicates rooted at
`Langlands.Shimura.UnitaryFundamentalLemma.UnitaryTangentVolume`, with suffixes
`IsAssociatedHaar`, `AssociatedUnitaryHaar`, and `AssociatedLinearHaar` in the unitary chart
module, and the torus identification in `Langlands.Shimura.Unitary.UnitaryTwistedNorm` used in U5.
Kottwitz 1986, pp. 243–244, gives geometric compatibility of Haar measures, and Kottwitz
1983, pp. 289–290, uses transport of invariant differential forms. Comparing with the
chart's specific Cayley-box prescription is an additional obligation.

**Use and residue characteristic.** U7 uses this to match the hypotheses on measures
in U1 and U2. At residue characteristic \(2\), use small enough boxes over the
characteristic-zero field.

### U7. Reduction from the chart to the core

**Statement form.** In `UnitaryChartDatum.lean` and `UnitaryChartRegularUnitReduction.lean`,
plan `chartUnitaryDatum` and `unitaryRegularUnitFundamentalLemma_of_core`. Identify the
topological groups with the product datum of U2 and intertwine the twists and norms. The
chart carries `linearLevel` to the units of the standard order on fixed factors and the
paired orders on exchanged factors. Its `unitaryLevel` corresponds to their fixed subgroup
under the chart twist, so these are the two levels obtained in U5. Transport regularity,
conjugacy, class representatives, and the integrable orbit
functions over the quotient measures, using U6 for the centralizer measures. Recover the
unit equality and the empty non-norm clause of U1.

**Inputs and source.** Use `Langlands.Shimura.KottwitzUnramified.chartEquiv` and
`Langlands.Shimura.KottwitzUnramified.UnramifiedChart.involution_eq` in
`Langlands.Shimura.Unitary.KottwitzChart`,
`Langlands.Shimura.CentralSimpleUnitaryData.unitaryLevel` and
`Langlands.Shimura.CentralSimpleUnitaryData.mem_unitaryLevel` in
`Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange`, and
`Langlands.Shimura.UnitaryFundamentalLemma.linearLevel` and
`Langlands.Shimura.UnitaryFundamentalLemma.chartTwist` in the unitary chart module.
This is the chart application of the unit transfer of
Kottwitz 1986, pp. 237–239 and 243–244.

**Use and residue characteristic.** This gives the chart conclusion in U5 and includes
residue characteristic \(2\). The chart already supplies \(J\). If a comparison of
unimodular Hermitian forms requires an integral basis change, use
`Langlands.Shimura.KottwitzUnramified.UnitTrace.exists_integral_orthonormal_basis_of_unit_trace`
in `Langlands.Shimura.Unitary.IntegralHermitianTraceCongruence`, with a unit trace from the
unramified quadratic residue extension and
`Langlands.LocalClassField.unramifiedUnitNorms` in
`Langlands.ClassFieldTheory.Local.UnitNormProof`. The older
`Langlands.Shimura.KottwitzUnramified.exists_integral_orthonormal_basis` in
`Langlands.Shimura.Unitary.IntegralHermitianCongruence` requires \(2\) to be a unit.

## Vocabulary on the charts

Names in the right two columns are used by the published chart modules. The similitude column
describes the analogous base change, with its own multiplier condition and its own twist.

| Object | U1, unitary chart | U2, local core | `UnitarySphericalFundamentalLemma.lean` | `KottwitzSphericalFundamentalLemma.lean` |
|---|---|---|---|---|
| Ordinary and twisted groups | Chart unitary and linear points | \(G=H^\vartheta\), \(H\) the units of the product algebra | `UnitaryPoints`, `LinearPoints` | `LocalPoints`, `UnramifiedExtensionDatum.ExtensionPoints`, both with a common multiplier |
| Levels | Chart levels | \(K_G=K_H^\vartheta\), \(K_H\) the units of the compatible product order | `unitaryLevel`, `linearLevel` | `UnramifiedChart.level`, `UnramifiedExtensionDatum.extensionSubgroup` |
| Twist and norm | Quadratic adjoint-inverse twist | \(\vartheta\), \(\delta\vartheta(\delta)\) | `chartTwist`, `twistedNorm` | `UnramifiedExtensionDatum.twist`, `.norm`, from the cyclic generator |
| Regular stable and norm fibres | Separable characteristic polynomials; chart stable and norm relations | \(H\)-conjugacy and twisted norm conjugacy in \(H\) | `IsUnitarySemisimple`, `IsUnitaryStablyConjugate`, `IsUnitaryNormOf` | `IsSemisimple`, `IsStablyConjugate`, `UnramifiedExtensionDatum.IsNormOf` |
| Centralizer measures and signs | Associated Haar measures; signs \(+1\) | Transports of one Haar measure on \(G_\gamma\) | `UnitaryTangentVolume.AssociatedUnitaryHaar`, `.AssociatedLinearHaar`, and `centralizerSign` on models | `CentralizerTangentVolume.AssociatedOrdinaryHaar`, `.AssociatedExtensionHaar`, and `centralizerSign` on models |
| Matching | `UnitaryRegularStableMatching` and its spherical and unit forms | `UnramifiedUnitaryRegularUnitFundamentalLemma` for the two units | `UnitaryStableMatching` and its spherical and unit forms | `UnramifiedExtensionDatum.StableMatching` and the similitude spherical and unit forms |
| Spherical map | Input to `UnitaryRegularSphericalFundamentalLemma` | Unit identity | `UnitarySphericalBaseChange`, `UnitarySphericalBaseChangeExistence` | `UnramifiedExtensionDatum.SphericalBaseChange` |

## The spherical case

The following items specify the remaining statements. Each addresses
local fields of characteristic zero, including residue characteristic \(2\). The global
choices occur at auxiliary places away from the prescribed local place. The cited
general-linear and special unitary results provide inputs or models at the points indicated.

### S1. Relative-place similitude statement

**Statement form.** Let \(F\) be a \(p\)-adic field, \(M/F\) an unramified quadratic étale
algebra, \(h\) its standard Hermitian form, and \(G=\mathrm{GU}(h)\) with multiplier in
\(F^\times\). Let \(L/F\) be a cyclic unramified étale algebra of degree \(l\) with generator
\(\sigma\), and use \(G(L)\) with the generator action and the iterated norm
\(\delta\,\sigma(\delta)\cdots\sigma^{l-1}(\delta)\). Interpret the norm by the stable class
it determines over \(F\) when it descends. Use hyperspecial levels from the
unramified model. For any spherical \(\phi\) over \(L\) and its normalized Satake norm image
\(b\phi\), require finite regular stable fibres, integrability of the orbit functions, and
\[
  \mathrm{SO}_{\gamma}(b\phi)
     =\sum_{[\delta]_\sigma\,:\,N_\sigma\delta\sim_{\rm st}\gamma}
        \mathrm{TO}_{\delta,\sigma}(\phi)
\]
for every regular semisimple \(\gamma\). The right side counts twisted conjugacy classes
with that stable norm and compatible torus measures. The left side sums over ordinary
rational classes, using the same transports. Include the assertion that the left side
vanishes off the norms.

**Source and inputs.** Clozel 1990, Theorem 1.1, p. 256, gives the stable matching
form. The adjoint quotient of this \(G\) is \(\mathrm{PGU}(h)\), and its kernel
\(Z(G)=\operatorname{Res}_{M/F}\mathbb G_m\) is induced, including when \(M\) is split.
Thus \(H^1(F,Z(G))=0\) by Hilbert 90, so \(G(F)\to G_{\mathrm{ad}}(F)\) is surjective.
This is Labesse's condition of *adjoint type* (1990, pp. 525–528), used in Propositions 8
and 9. Use the same criterion after unramified extension and for the relevant standard
Levis. In a Levi the general linear blocks have restriction-of-scalars centres, with the
remaining similitude block or free multiplier torus. The chart statement uses
`Langlands.Shimura.KottwitzLocal.UnramifiedExtensionDatum.StableMatching` and
`Langlands.Shimura.KottwitzLocal.UnramifiedExtensionDatum.SphericalBaseChange` in the
similitude chart module as interfaces.
The proved `Langlands.BaseChange.fundamentalLemma` in `Langlands.BaseChange.FundamentalLemma`
gives the general-linear comparison. S14 uses the resulting matching for the chart
statements. Residue characteristic \(2\) allows the same induced centre and hyperspecial model.

### S2. Cyclic similitude units

**Statement form.** Establish S1 for the two hyperspecial units in arbitrary cyclic degree.
Compare fixed cosets, norm fibres, and quotient measures for the smooth unramified similitude
models, keeping the multiplier torus. For a cyclic product of fields, use the cycle norm to
reduce to the field extension of one factor, with convolution at a completely split place.

**Source and inputs.** Kottwitz 1986, pp. 237–244, treats the unramified field case, with
the passage through central extensions in §4, pp. 249–250. Use U3 and the smooth integral
Lang input of U4 for the degree-\(l\) Frobenius power. Extend the regular class and lattice
finiteness arguments of U5 with the similitude condition, and check the torus transports
in the cyclic product reduction. The Library has
`Langlands.BaseChange.unitFundamentalLemma` in `Langlands.BaseChange.UnitFundamentalLemma`
and the general-linear split convolution model
`Langlands.BaseChange.areConcordant_cyclicProduct_of_splitFiberConvolution` in
`Langlands.BaseChange.CyclicProductConcordance`. Use Arthur–Clozel 1989, Chapter I, §5,
pp. 48–49, for the cyclic-product norm and measure calculation.
S3 uses the Levi units, S11 uses the units at good places, and S13 uses their calibration value.
Smooth lifting and the deep unit bounds include \(2\).

### S3. Matching regular elementary functions

**Statement form.** For regular positive torus parameters \(t\) that are norms of
twisted parameters \(u\sigma\), choose compatible Levis, level subgroups with Iwahori
factorization, and compact cosets \(tK_t\) and \(uK_{t,L}\sigma\). Form elementary
functions from their conjugation saturations under the levels, with the volume factors
in the orbital calculation. Require regular stable matching of the two functions by
reducing the supported orbital integrals to the unit identity in the appropriate Levi.

**Source and inputs.** Labesse 1990, §2, Proposition 3, pp. 520–522, and S2 for the
Levi units. `Langlands.BaseChange.regularElementaryConcordance`, in
`Langlands.BaseChange.RegularElementaryConcordance`, gives the corresponding
general-linear input. S4 computes traces of these tests and S11 uses the pairs at
the prescribed place. The level factorizations and positivity conditions are over
the local valuation and include residue characteristic \(2\).

### S4. Trace of an elementary function

**Statement form.** Express the trace on an admissible representation, and the twisted
trace on an admissible representation with a cyclic intertwiner, in terms of the
appropriate Jacquet character at the torus parameter. Fix the modulus and Haar
conventions in both formulas. In Labesse's unnormalized Jacquet convention the density
factor in the change of variables is \(q^{2\langle \tau,\rho\rangle}\), for the
cocharacter parameter \(\tau\) and residue cardinality \(q\). The trace is this
factor times the average of the Jacquet character at \(mt\) over \(m\in K_t\).
Show that only subquotients of unramified principal series contribute to these tests.

**Source and inputs.** Labesse 1990, §3, Propositions 4–5, pp. 522–523, and Casselman
1977, pp. 103–105. Use S3's Iwahori factorizations and the
general-linear exactness model `Langlands.Parabolic.normalizedJacquetExactness` in
`Langlands.Representation.Parabolic.NormalizedJacquetExactnessProof`. S7 uses the Jacquet
trace formulas. The character calculation is over characteristic-zero coefficients,
with no restriction at \(2\).

### S5. Jacquet characters and the spherical Langlands quotient

**Statement form.** For normalized induction \(I(\lambda)\) of an unramified torus
character, compute its Jacquet weights with multiplicities indexed by the Weyl group.
Factor the spherical intertwining scalar into its rank-one \(c\)-functions. Identify
the spherical constituent as the Langlands quotient for the dominant parameter and
the spherical subrepresentation for the antidominant choice, with a one-dimensional
hyperspecial line.

**Source and inputs.** Casselman 1980, §§2–3, pp. 394–399, and Labesse 1990, §4,
Proposition 6, pp. 523–524. Use S4's normalization, Cartier 1979, §4.4, pp. 150–152,
and the Iwasawa and Satake data of S1, with `Langlands.Shimura.KottwitzLocal.IwasawaExponents`
in `Langlands.Shimura.Unitary.KottwitzSphericalBaseChange` as the chart model.
Include multipliable roots with their
rank-one parameters. The \(c\)-functions and Jacquet weights feed S6 and S7, with the
same formulas in terms of residue cardinalities at \(2\).

### S6. Irreducibility for unitary unramified parameters

**Statement form.** For the similitude group of S1, its unramified scalar extensions,
and the Levis needed for an antidominant parameter, establish irreducibility of
normalized induction from an unramified unitary character. Compute the reflection
subgroup of the unitary parameter stabilizer by the rank-one intertwining tests.
Check the full torus character lattice and the tests at roots of both lengths,
including the multipliable-root case. Use the \(R\)-group description to show that
the stabilizer is generated by the reflections from those tests and that the
commuting algebra is scalar.

**Source and inputs.** Keys 1982, §§2–4, pp. 398–401, supplies the rank-one tests and
the commuting-algebra description. Use the root data of S1 and the \(c\)-functions
of S5 to verify the stabilizer calculation for these groups and Levis. S7 uses the
Levi irreducibility. The intended rank-one calculation includes residue characteristic \(2\).

### S7. Separation of the spherical constituent

**Statement form.** For an antidominant parameter show that the spherical
subrepresentation contains the Jacquet weights indexed by the Weyl group of the Levi
of the absolute-value parameter, including all indices fixing the inducing character.
Deduce that the inducing weight distinguishes the spherical constituent from the other
irreducible subquotients. In the twisted trace formula use the cyclic action on the
Weyl indices, and keep the fixed-index contributions with the intertwiner normalized
to act as the identity on the spherical line.

**Source and inputs.** Labesse 1990, Propositions 7, 8 and \(7'\), pp. 524–527,
uses antidominance and unitary principal-series irreducibility in that Levi.
Use S1 and S4–S6 for the Jacquet and trace inputs. S8 uses the separation, with the
same weight and fixed-index assertions at \(2\).

### S8. Replacement of elementary traces by spherical traces

**Statement form.** Given a finite identity of ordinary and twisted traces on all
the regular elementary pairs of S3, deduce the identity on \((b\phi,\phi)\) for
arbitrary spherical \(\phi\). Use independence of characters on the positive torus
and S7 to extract the spherical terms. Group base characters with equal pullback by
the cyclic norm, since the elementary pairs detect their common restriction.
On the extension side use the normalized cyclic extension of each invariant spherical
representation.

**Source and inputs.** Labesse 1990, Proposition 9, pp. 527–528, and the Satake
character identity. The Library's
`Langlands.BaseChange.regularElementarySphericalTraceReplacement` in
`Langlands.BaseChange.RegularElementarySphericalTraceReplacement` gives a finite
trace separation argument for the general linear group. S13 uses the trace replacement
at the prescribed place, including residue characteristic \(2\).

### S9. Regular classes and the local vanishing off norms

**Statement form.** Describe ordinary and twisted regular classes using the étale
centralizer algebra, its adjoint involution and the multiplier equation. Compute
norms on its field and exchanged factors and impose the ambient similitude condition.
Use this to identify the tori, transports, and finite regular fibres of S1. For an
elliptic element apply the abelianized norm criterion and a norm-trivial character.
The character is unramified by unit norm surjectivity on the torus. The Satake
norm image is invariant under twisting by that character, giving vanishing at a
point detected by it and thus on its stable class. For nonelliptic regular elements
use compatibility with normalized constant terms and the elliptic criterion in the
appropriate Levi.

**Source and inputs.** Labesse 1999, Proposition 2.5.3, pp. 61–62, Lemme 3.7.1,
pp. 90–91, and Proposition 3.7.2 and its remark, p. 91. For the class description
use the U5 Gram and twisted-centralizer data, and the field-algebra model
`Langlands.BaseChange.isNorm_iff_centralizerAlgebra_product` in
`Langlands.BaseChange.RegularNormCentralizerAlgebra` for the general linear group.
S13 uses the vanishing to complete S1. The local abelianization argument includes
residue characteristic \(2\).

### S10. Global realization on an anisotropic inner form

**Statement form.** Realize S1 at a place \(v_0\) of a totally real field \(k\), on
the similitude group \(G\) of a degree-\(n\) division algebra with involution of the
second kind over a CM field \(M/k\). Choose a totally real cyclic \(L/k\) of degree
\(l\) with the prescribed cyclic algebra at \(v_0\) and write \(\widetilde G\) for
\(\operatorname{Res}_{L/k}G_L\). Require \(L\) to split at the places where \(G\) is
an inner form distinct from its quasi-split form, including a CM-split place with
division index \(n\). This preserves division after extending to \(ML\). Choose an
auxiliary finite place \(v_1\) where \(G\) is unramified quasi-split, \(M/k\) is inert
and \(L/k\) is an unramified field extension of degree \(l\). Prescribe the other
auxiliary places for S11. Require weak approximation at the test places and
compactness of both adelic quotients modulo their positive split centres.

**Source and inputs.** This adapts the globalization of Clozel 1990, §6, pp. 282–297,
and Labesse 1990, §6, pp. 528–529, to the division-algebra setting of Clozel 1991, §4,
pp. 122–126. Models in the Library are
`Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus_isSplitComponent` and
`Langlands.Shimura.AlgebraInvolution.SchemeModel.unitaryGroupScheme_isAnisotropic`
in `Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre` and
`Langlands.Shimura.FiniteUnitary.harrisEvenOnePlaceDatum` in
`Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum`. This gives the setting for
S11 and S12. The prescribed place may lie over \(2\).

### S11. Tests and the two simple trace formulas

**Statement form.** Construct tensor tests \(f,\phi\) with the following local
conditions and finite regular geometric support. Use product Haar measures on the
full adelic groups and divide by their positive split centres \(A,\widetilde A\).
In both cases give the scalar \(r>0\), embedded at every real place and trivial at
the finite places, measure \(dr/r\). The generator fixes \(\widetilde A\). Write
\(f^1,\phi^1\) for the corresponding central averages on the norm-one sections of
the quotients.

- At \(v_0\) start with all pairs of S3. Keep the outside tests fixed when applying the
  trace replacement.
- At \(v_1\) use the twisted Kottwitz test and the generalized ordinary test
  \((h^1/h^0)\xi f_{\mathrm{EP}}\) of Labesse 1999, Proposition 3.9.2. Use the
  split-centre cutoff of §3.9 on both sides. For \(F=k_{v_1}\), \(E=L_{v_1}\),
  write \(D=G/G_{\mathrm{der}}\) and let \(\xi\) be the sum of characters of
  \(D(F)/N D(E)\), evaluated on the abelianization of \(g\). Here
  \(h^0=[D(F):N D(E)]\) and \(h^1=|\ker(H^1(F,D)\to H^1(E,D))|\). Thus the ordinary
  test is \(h^1 f_{\mathrm{EP}}\) on the abelianized norm subgroup and is zero
  elsewhere. In S12 the cocentre calculation gives \(h^1=\gcd(2,n,l)\) at this
  place. Impose local ellipticity modulo the split centre on every term
  contributing at \(v_1\). The required localization is the injection of both
  obstruction character groups of S12 at \(v_1\).
- At a separate regular cutoff place, choose matching tests supported on the regular
  locus and its twisted norm preimage, with ellipticity there for the elliptic
  comparison. At auxiliary completely split places use cyclic permutation and
  convolution, including for any needed elliptic test at a split division place.
- At the other finitely many exceptional places, use local regular matched bumps with
  the required nonzero orbital values. At good places use the units of S2. At the real
  places the cyclic algebra is split, so use cyclic-product tests and vary them to
  isolate archimedean spectral types.

**Source and inputs.** Labesse 1990, §6, pp. 528–529, Labesse 1999, §3.9,
pp. 92–95, and Haines 2009, §§8.1–8.2, pp. 44–46, give the test-function strategy
and the need for the auxiliary splitting conditions. Apply the proved
`Langlands.TraceFormula.groupSchemeCompactQuotientTraceFormula` in
`Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaProof` and
`Langlands.TraceFormula.groupSchemeSimpleTwistedTraceFormula` in
`Langlands.TraceFormula.GroupSchemeSimpleTwistedTraceFormula`, under their character,
compactness, closed-orbit, finite-support, measure and trace-class hypotheses.
Establish those hypotheses for the chosen groups and tests, including the convolution
test form for the ordinary formula and the product measure disintegration along the
positive split centres. This gives the geometric sums for S12 and S13. At a prescribed
dyadic place use S3, with auxiliary tests away from it.

### S12. Rational classes above an adelic norm class

**Statement form.** Index the two finite regular geometric sums by ordinary
rational stable classes. For a twisted rational element, descend the field generated
by its regular ordered norm over \(ML\) by \(\operatorname{Ad}(\delta)\sigma\).
The result is a field over \(M\), with the involution and the norm element of
multiplier \(N_{L/k}\nu(\delta)\). Plan its embedding in the base division algebra
with involution by the field embedding principle of Prasad–Rapinchuk. Use the local
product at places split in \(L\) and the existence of stable norms on the quasi-split
group at the other places to obtain the local embeddings.

For each resulting regular centralizer torus \(T\), use one transported Haar measure
on \(T(\mathbb A_k)\) and on the corresponding twisted centralizer. Let \(V_1(T)\)
and \(V_\sigma(T)\) be the respective rational centralizer quotient volumes after
dividing by the positive split centres, using the measures of S11. Plan the identity
\(V_\sigma(T)=V_1(T)\) under the torus identification, which identifies the scalar
subgroups by \(r\mapsto r\). In each adelic class in the image, the rational lift
count is \(m(T)=|\ker^1(k,T)|\) on both sides, where \(\ker^1\) is the
everywhere locally trivial subgroup of \(H^1\).

Use the cocentres \(D\) and \(\widetilde D=\operatorname{Res}_{L/k}D_L\). With
\(\Gamma=\operatorname{Gal}(\bar k/k)\) define the ordinary and twisted obstruction
character groups by
\[
 A_1(T)=\frac{\pi_0(\widehat T^\Gamma)}
                 {\operatorname{im}\pi_0(\widehat D^\Gamma)},\qquad
 A_\sigma(T)=\frac{\pi_0(\widehat T^\Gamma)}
                 {\operatorname{im}\pi_0(\widehat{\widetilde D}^{\,\Gamma})}.
\]
The second map uses the product of the dual restriction-of-scalars coordinates
followed by \(\widehat D\hookrightarrow\widehat T\). Show that localization
has image cut out by the trivial obstruction on each side, using the
adelic torus cocycles and the ambient Hasse principles. The ordinary and twisted
indicators of this image are the character averages
\(|A_j(T)|^{-1}\sum_{\kappa\in A_j(T)}\kappa(\operatorname{obs}_j)\) for
\(j=1,\sigma\).

Compute \(D\) in the reduced determinant and multiplier coordinates
\((z,\lambda)\) with \(N_{M/k}z=\lambda^n\). For odd \(n\) it is
\(\operatorname{Res}_{M/k}\mathbb G_m\). For even \(n\) it is
\(\mathbb G_m\times\operatorname{Res}^{1}_{M/k}\mathbb G_m\), with second
coordinate \(z\lambda^{-n/2}\). The derived groups are simply connected.
Use the Hasse principle for these derived groups and the cyclic Hasse
norm theorem for the cocentres to obtain \(\ker^1(k,G)=\ker^1(k,\widetilde G)=1\).
The component group of \(\widehat D^\Gamma\) has order \(d=\gcd(2,n)\).
Since \(M\) and \(L\) are disjoint over \(k\), the product map from the fixed
dual of \(\widetilde D\) induces multiplication by \(l\) on these components.

At \(v_1\) check the same ordinary and twisted images in the local dual
cocentre. The ordinary image is unchanged by CM inertness. For odd \(l\)
the local product map has full component image. For even \(l\), \(E\) contains
the local CM field and the fixed dual of the local restriction of scalars is
connected, giving trivial component image. Local duality and the calculation
of \(H^1(F,D)\to H^1(E,D)\) give the \(h^1\) of S11. Ellipticity at \(v_1\)
identifies the identity components of the global and local fixed duals of
\(T\) with \((\widehat D^\Gamma)^0\). This gives injectivity of localization on
the quotients \(A_1(T), A_\sigma(T)\). The local sums on the stabilizing tests
are then character sums on the local rational fibres, with constant orbital
values. Plan their orthogonality for each nontrivial global character.

After this averaging the weights multiplying the unrestricted adelic stable
sums for \(f^1,\phi^1\) are
\[
 W_1(T)=\frac{m(T)V_1(T)}{|A_1(T)|},\qquad
 W_\sigma(T)=\frac{m(T)V_\sigma(T)}{|A_\sigma(T)|}.
\]
In these quotient measures the twisted-over-ordinary weight ratio is
\(1/\gcd(d,l)\). Use the reciprocals of the obstruction group orders in this
ratio, as dictated by the indicator average.

**Source and inputs.** Use Kottwitz 1982, §3, pp. 788–789, Proposition 5.7 and
Lemma 5.8, pp. 804–806, for class and centralizer descriptions. For the
rational norm representative use Labesse 1999, Theorem 2.4.2, p. 56, locally,
and Prasad–Rapinchuk, Theorem 4.1, preprint p. 13. For the Hasse and
localization steps see Labesse 1999, §§1.6 and 1.9, pp. 30–35 and 46–48,
and Theorem 2.6.3, pp. 64–66. The regular cocycle and character-average formulas
are in Clozel 1990, (6.6)–(6.19), pp. 285–290, with the ordinary denominator
in (6.22), p. 291. The component-group index is the one displayed in (6.21)
and in Haines 2009, Remark 8.3.2, p. 46. Use Clozel 1990, Lemma 6.5,
pp. 288–290, and Haines 2009, Lemma 8.4.1, p. 48, for the localization
method with the cocentre condition verified above.
Use `Langlands.ClassFieldTheory.Global.cyclicHasseNorm` in
`Langlands.ClassFieldTheory.Global.CyclicHasseNormProof` for the field norm theorem.
For the quadratic unitary case the Library proves the fibre-weight identity
`Langlands.Shimura.HarrisClozel.exists_sum_fibre_twistedOrbitalTerm_eq_half` in
`Langlands.Shimura.Unitary.HarrisClozelFibreGeometricSum`, using the real sign
translation, with `Langlands.Shimura.HarrisClozel.regularNormGram_obstruction_eq_one`
in `Langlands.Shimura.Unitary.HarrisClozelRegularGramObstruction` and
`Langlands.Shimura.HarrisClozel.isTwistedConjugate_regularNormAdelicFibre_iff`
in `Langlands.Shimura.Unitary.HarrisClozelAdelicNormObstruction`. The class count
and ratio for the degree-\(l\) similitude case supply S13's geometric comparison.
The field norm theorem and localization kernels include the dyadic places.

### S13. Comparison, extraction and calibration

**Statement form.** Deduce the trace identity for the matched elementary tests of
S11, with the trace operators formed from the full adelic tests on the positive
split-centre quotients. In the central averages of the surviving stable terms the
element norm sends \(\widetilde A\to A\) by \(r\mapsto r^l\). Moving a twisted
test argument by \(r\) moves its ordinary norm argument by \(r^l\). Push forward the
measure of S11 to get \(l^{-1}\,dr/r\) on \(A\). Thus the planned comparison is
\[
 \operatorname{tr}(R(\phi)I_\sigma)=c\,\operatorname{tr}(r(f)),
 \qquad
 c=\frac{1}{l}\frac{W_\sigma(T)}{W_1(T)}
   =\frac{1}{l\,\gcd(2,n,l)} .
\]
The ratio is independent of \(T\) and of the tests. Fix the archimedean types and
other local tests, use the common Iwahori level at \(v_0\) to obtain finite spectral
sums, and apply S8 to reassemble the trace identity for spherical pairs. Vary the
auxiliary tests to isolate a rational regular norm class with nonzero orbital
factors away from \(v_0\). Divide out the weights, the central averaging factor and
the matched outside terms. Check the conversion to the volume-one local orbital
measures by repeating the isolated comparison at a nonzero unit pair. In the
elliptic torus take a regular norm and a lift sufficiently close to the identity
to lie in the two hyperspecial levels. S2 fixes the remaining local factor to \(1\)
with the same torus transports. Use weak approximation of norm lifts and
continuity on the regular locus for the elliptic identities. Use local constant
terms and descent to Levis for the nonelliptic regular identities. S9 supplies
the vanishing off norms.

**Source and inputs.** Clozel 1990, (6.20)–(6.22), p. 291, (6.23), p. 294, and p. 295 at norms,
Labesse 1990, pp. 528–529, and Haines 2009, §8.3, pp. 46–47. Clozel 1991,
Lemma 4.6, pp. 125–126, gives a separate quadratic unitary comparison with global
factor \(1/2\). S14 uses the local matching of S1 obtained from this comparison.
A prescribed place over \(2\) uses the same unit calibration and continuity.

### S14. From relative places to chart matchings

**Statement form.** Over \(F_0=\mathbb Q_p\) and its unramified cyclic extension
\(E_0\), use the ambient products \(P_0=\prod_i G_i(F_i)\) and
\(P_E=\prod_i G_i(F_i\otimes_{F_0}E_0)\) of the relative similitude groups.
Write \(B_j=\nu(P_j)\) for their multiplier images. Let \(C_j\) be the common
scalar subgroup from \(F_0^\times\) or \(E_0^\times\), respectively.
The chart groups are \(J_j=\nu^{-1}(C_j)\), with \(Q_j=B_j\cap C_j\). Use
the same comparison with \(C_j=\{1\}\) for the unitary reduction, at each
relative place with its CM cyclic algebra of degree two. Identify that
generator on the linear coordinates with the chart twist of U7, including
exchange at split places.

- **Norms and classes.** Require the scalar condition
  \(s=\nu(\gamma)\in N_{E_0/F_0}Q_E\) as well as the relative norm conditions.
  At such a scalar, compare the ambient relative stable norm fibre with the
  chart fibre by adjusting each ambient twisted class to a chosen common
  multiplier above \(s\). Use Hilbert 90 on units and the permutation valuation
  lattices for the multiplier images. For geometric conjugacy at the same
  multiplier, use the surjections from the geometric centralizer tori to the
  scalar factors to adjust a conjugator.
  Inside an ambient ordinary class of \(\gamma\), the chart rational classes are
  indexed by \(B_0/(\nu(T_1)Q_0)\), for \(T_1=Z_{P_0}(\gamma)\).
  Inside an ambient twisted class of \(\delta\) meeting the chart, use
  \(B_{E,\sigma}/(\nu(T_\sigma)Q_E)\), where \(T_\sigma\) is the ambient twisted
  centralizer and
  \[
    B_{E,\sigma}=\{b\in B_E:\sigma(b)/b\in Q_E\}.
  \]
  These are the multiplier descriptions of the two quotients by the ambient
  centralizer on the left and the chart group on the right. Use the central
  scalar norms to bound the indices and obtain finite chart fibres. Transport
  the centralizer in each fibre as the intersection with \(J_j\).
- **Hecke functions and Satake.** Extend each chart double-coset function to the
  ambient double coset with the same Cartan cocharacter. Use central integral
  scalars with all unit multipliers to identify its restriction to \(J_j\)
  with the original chart double coset. The extended functions use the
  cocharacter lattice with common multiplier valuations, or with zero multiplier
  valuation in the unitary reduction. The unipotent radicals are unchanged by
  the central reduction. Compare the normalized Satake transforms on these
  sublattices, using the same modulus weights there. The cyclic norm on
  cocharacters preserves the constraint and sends the common multiplier
  valuation to \(l\) times that valuation. Check the scalar non-norm vanishing
  from this support and the norm on unramified units.
- **Quotient measures.** Disintegrate the ambient orbital quotients over
  \(\nu(T_j)\backslash B_j/Q_j\), with fibres the chart orbital quotients
  for the conjugated representatives. Normalize the image of the product
  unit multipliers in \(B_j/Q_j\) to have volume one. On the image of
  \(\nu(T_j)\) give its intersection with the image of the product unit
  multipliers volume one. Choose the ambient torus Haar from this measure
  and the chart torus Haar.
  In the ordinary case the unit image is contained in the torus image.
  In the twisted case the extended test contributes only above
  \(B_{E,\sigma}\nu(K_{P_E})\), where \(K_{P_E}\) is the product level.
  Use unit Hilbert 90 to compare \(B_{E,\sigma}\) with \(B_E^\sigma Q_E\).
  The invariant unit multipliers come from the \(\sigma\)-fixed ambient centre, so each
  twisted chart class indexes one compact piece of quotient mass one.
  Under the associated torus identification, \(\nu(T_\sigma)\) is
  \(\nu(T_1)\) in the invariant multiplier coordinates, and its intersection
  with \(Q_E\) corresponds to \(\nu(T_1)\cap Q_0\). Use this identification
  for the two unit quotient normalizations and for the chart Haar transports,
  comparing them with the associated tangent measures as in U6. This gives
  the ordinary and twisted sums over chart classes from the product orbital
  integrals, including integrability.

Apply the product identities to the ambient groups on tensor tests and their
linear span. Use the fibre comparisons and the constrained Satake map to recover
`UnitaryRegularSphericalFundamentalLemma` and the regular spherical and unit forms
of the similitude statement.

**Source and inputs.** Kottwitz 1986, §4, pp. 249–250, Clozel 1990, §6.1, pp. 282–285,
and Kottwitz's charts as in U7. Use `Langlands.TraceFormula.orbitalIntegral_piTensor`
in `Langlands.TraceFormula.PiOrbitalProductFormula` for the ambient product formula.
The separate scalar calculation is modeled by
`Langlands.Shimura.KottwitzLocal.exists_isNormOf_of_isNorm_baseCoordinates` in
`Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity`. For unit multipliers
use `Langlands.LocalClassField.unramifiedUnitNorms` in
`Langlands.ClassFieldTheory.Local.UnitNormProof`. The chart matchings feed Clozel's
descent and the bridge in S16. These comparisons include residue characteristic \(2\).

### S15. Existence of the unitary Satake map

**Statement form.** Construct `UnitarySphericalBaseChange` for the unitary chart
and prove `UnitarySphericalBaseChangeExistence` by normalized Satake. Prove the
norm-exponent map takes the spherical Satake image on the linear side to the
unitary Satake image, and check the algebra map over the rational Hecke coefficients,
with its unit and the relative Weyl invariance. Use the weights of the chart transforms,
including their relation under the norm of cocharacters.

**Source and inputs.** Cartier 1979, §4.2, pp. 146–148, Clozel 1990, pp. 255–256,
and `Langlands.Shimura.CentralSimpleUnitaryData.unitaryChartIwasawa` in
`Langlands.Shimura.Unitary.UnitaryChartIwasawa`. The published
`Langlands.Shimura.KottwitzLocal.sphericalBaseChangeExistence` in
`Langlands.Shimura.Unitary.KottwitzSphericalBaseChangeExistenceProof` supplies
the Satake map for Kottwitz test data. The unitary map serves S14 and the local clause
of Clozel's descent. The normalized transforms and the map use all unramified primes,
including \(2\).

### S16. Bridge to the test functions in the point count

**Statement form.** Specialize the regular similitude comparison to the
extension of `TestDatum` of degree \(\operatorname{localDegree}(p,\theta,n_{\rm fun})j\),
its cyclic generator, its \(K\)-double coset test \(\phi_j\), and its Satake image
`B.fj`. Compare `Langlands.Shimura.KottwitzLocal.CentralizerTangentVolume.AssociatedExtensionHaar`
in the similitude chart module and
`Langlands.Shimura.KottwitzLocal.CentralizerTangentVolume.AssociatedTwistedHaar`
in `Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer`. Identify the two quotient-measure
conventions and unfold the regular specialization of
`StableOrbitalMatchingIdentity`, including the regular non-norm vanishing. This is
the regular part of `SimilitudeSphericalFundamentalLemmaImpliesKottwitz`.

**Source and inputs.** Kottwitz 1992, pp. 661–663, the step from (5.1) to (5.2).
Use `Langlands.Shimura.KottwitzLocal.TestDatum`, `.TestDatum.phi`, `.TestDatum.twist`
and `.TestDatum.norm` in `Langlands.Shimura.Unitary.KottwitzLocalTestDatum` and
`Langlands.Shimura.KottwitzLocal.SphericalBaseChange.fj` in
`Langlands.Shimura.Unitary.KottwitzSphericalBaseChange`.
`Langlands.Shimura.KottwitzLocal.splitChartRegularStableOrbitalMatching` in
`Langlands.Shimura.Unitary.KottwitzSplitChartRegularIdentity` gives the split chart
regular identity for these test data. The resulting identity is the regular local
input to the Harris CM tower and includes good dyadic primes under the chart hypotheses.

## Normalizations

- **Group and quotient Haar measures.** Both hyperspecial subgroups have volume
  \(1\). Quotient Haar measures are relative to the chosen group and centralizer
  measures. U2 permits any one centralizer Haar measure and uses its transports on
  the entire regular norm fibre. On the chart, `UnitaryTangentVolume.IsAssociatedHaar`
  prescribes the volumes of sufficiently small tangent boxes in Cayley coordinates.
  U6 identifies this family with U2's choices. The similitude bridge likewise
  compares the corresponding ordinary and extended tangent-volume predicates.
- **Satake weights.** The unitary chart multiplies a term of `unitarySatake` by
  \(p^{-\mathrm{rhoPairing}(a)/4}\) and a term of `linearSatake` by
  \(p^{-\mathrm{rhoPairing}(b)/2}\). For \(a=\operatorname{normExponents}(b)\),
  \(\mathrm{rhoPairing}(a)=2\,\mathrm{rhoPairing}(b)\). In
  `Langlands.Shimura.Unitary.KottwitzSphericalBaseChange`,
  `Langlands.Shimura.KottwitzLocal.satakeTransform` uses
  \((\sqrt p)^{-r\,\mathrm{twoRhoPairing}}\), with \(r=1\) on the base side and
  \(r=l\) on the extension side.
- **Global scalar.** The geometric weights of S12 are \(m(T)V_j(T)/|A_j(T)|\)
  before converting the central averages of the matching tests. The test
  averages use \(dr/r\) on both positive scalar centres. The norm on those
  centres contributes \(1/l\), so the coefficient of the ordinary trace in
  S13 is \(1/(l\,\gcd(2,n,l))\). The nonzero unit comparison in S13 fixes the
  conversion to the local volume-one orbital measures.

## Scope of the trace comparison

The spectral comparison uses the simple compact-quotient and simple twisted
trace formulas. Its regular geometric calculation concerns rational classes in
adelic fibres and the vanishing of the nontrivial obstruction characters on the
chosen tests. The invariant and stable trace formulas, the discrete comparison
of Arthur–Clozel and its consequences, and Arthur's endoscopic classification are
outside this programme. The off-norm assertion is the local argument of S9.
Labesse 1999, p. 91, explains the local-global obstruction to the argument for this
assertion in Clozel 1990, pp. 294–295. Singular semisimple classes and unitary Shalika
germs belong to the separate extension beyond the regular locus.

## Sources

The page numbers below are printed locators in the cited editions. The identifiers name
the retained sources, with SHA-256 fingerprints of their files.

- **Kottwitz 1986**, *Base change for unit elements of Hecke algebras*, Compositio Math.
  60, 237–250. Matching on pp. 237–239, §1 on pp. 239–244, the torus description in
  §2 on pp. 244–245, and the central reduction in §4 on pp. 249–250.
  `kottwitz-1986-base-change-unit-elements`,
  `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
  [Numdam](https://archive.numdam.org/item/CM_1986__60_2_237_0/)
- **Clozel 1990**, *The fundamental lemma for stable base change*, Duke Math. J. 61,
  255–302. Theorem 1.1 on p. 256, §6 on pp. 282–297, and the scope boundary in §7
  on pp. 297–301. `clozel-1990-fundamental-lemma-stable-base-change`,
  `05ca039ff13a9b502d218e542e582ff192d6d46ba34546623bef7d017f6800b8`.
  [Journal article](https://doi.org/10.1215/S0012-7094-90-06112-5)
- **Labesse 1990**, *Fonctions élémentaires et lemme fondamental pour le changement
  de base stable*, Duke Math. J. 61, 519–530. Elementary functions and traces on
  pp. 520–523, principal series on pp. 523–525, Propositions 8 and 9 on pp. 525–528,
  and globalization on pp. 528–529. `labesse-1990-fonctions-elementaires`,
  `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
- **Labesse 1999**, *Cohomologie, stabilisation et changement de base*, Astérisque 257.
  Abelianized cohomology and localization in §§1.6 and 1.9, pp. 30–35 and 46–48,
  Theorem 2.4.2 on p. 56, Proposition 2.5.3 on pp. 61–62, Theorem 2.6.3 on pp. 64–66,
  the local vanishing on pp. 90–91, and the Kottwitz tests on pp. 92–95.
  `labesse-1999-cohomologie-stabilisation-changement-de-base`,
  `0a1c3bf2f209be6708acafe2a076dca9665e7064ee8d4788f2e9a3825d8a7fcb`.
  [Numdam](https://numdam.org/item/AST_1999__257__R1_0/)
- **Prasad–Rapinchuk 2010**, *Local-global principles for embedding of fields
  with involution into simple algebras with involution*, Comment. Math. Helv.
  85, 583–645. Theorem 4.1 on p. 13 of arXiv:0806.0596v5.
  `prasad-rapinchuk-2010-embedding-fields-involution`,
  `949df4d66b6ff7561ed36de8638a909543a582aa51e2f276e410c6ac624cfa79`.
  [Authors' preprint](https://arxiv.org/abs/0806.0596v5)
- **Clozel 1991**, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73, 97–145. The quadratic
  comparison in §4, pp. 122–126, especially Lemma 4.6 on pp. 125–126.
  `clozel-1991-selfdual-galois`,
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
- **Lang 1956**, *Algebraic groups over finite fields*, Amer. J. Math. 78, 555–563.
  Corollary to Theorem 1 on p. 557. `lang-1956-algebraic-groups-over-finite-fields`,
  `665286caefaa894cf789f3b4ce3027accdf4d583836e8b13aafeab744373b44d`.
- **Greenberg 1961**, *Schemata over local rings*, Ann. of Math. 73, 624–648.
  The realization functor in §4, p. 643. `greenberg-1961-schemata-over-local-rings`,
  `60c817214dc0952e98250e12a00ea17569e3a2c9d832e1e345282a2652a8b8c8`.
  Part II, Ann. of Math. 78 (1963), 256–266, is the reference for integral Lang
  cited in `kottwitz-1986-base-change-unit-elements` on p. 240.
  [Part II bibliographic record](https://www.jstor.org/stable/1970342)
- **Casselman 1977**, *Characters and Jacquet modules*, Math. Ann. 230, 101–105.
  The character comparison on pp. 103–105, especially Theorem 5.2 on p. 104.
  `casselman-1977-characters-and-jacquet-modules`,
  `281d6e9f98c1b161bb4b357646bdca21aa51dbf076ff4c4d17ecd112f3ccaa49`.
- **Casselman 1980**, *The unramified principal series of p-adic groups I. The spherical
  function*, Compositio Math. 40, 387–406. Jacquet data, the spherical scalar and
  rank-one factors in §§2–3, pp. 394–399.
  `casselman-1980-unramified-principal-series-spherical-function`,
  `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
  [Numdam](https://www.numdam.org/item/CM_1980__40_3_387_0/)
- **Keys 1982**, *Reducibility of unramified unitary principal series representations
  of p-adic groups and class-1 representations*, Math. Ann. 260, 397–402. Rank-one and \(R\)-group calculations
  in §§2–4, pp. 398–401. `keys-1982-reducibility-unramified-unitary-principal-series`,
  `f0d598d7b84295069c7c360c4fcf6142deacb0b53a6f8e8988f54356827fbb26`.
  [Journal article](https://doi.org/10.1007/BF01457019)
- **Cartier 1979**, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure
  Math. 33, Part 1, 111–155. Satake in §4.2, pp. 146–148, and spherical
  representations in §4.4, pp. 150–152. `cartier-1979-representations-padic-groups`,
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
- **Kottwitz 1982**, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49,
  785–806. Stable classes in §3, pp. 788–789, and Proposition 5.7 and Lemma 5.8
  with the twisted class description on pp. 804–806.
  `kottwitz-1982-rational-conjugacy-classes`,
  `ec03ca86863460971ac845f2b3b85b5e046eed6e307419496027a15951ee95e3`.
- **Kottwitz 1983**, *Sign changes in harmonic analysis on reductive groups*,
  Trans. Amer. Math. Soc. 278, 289–297. Invariant forms on pp. 289–290 and the rank
  formula on pp. 296–297. `kottwitz-1983-sign-changes`,
  `9bdbf64858d46793ef9177c0ff542c78c885d4f5519d8dd742fe7418aea3980c`.
  [Journal article](https://doi.org/10.1090/S0002-9947-1983-0697075-6)
- **Arthur–Clozel 1989**, *Simple algebras, base change, and the advanced theory of the
  trace formula*, Ann. of Math. Studies 120. Chapter I, §5, pp. 48–49, for the cyclic
  product. `arthur-clozel-1989-base-change`,
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- **Haines 2009**, *The base change fundamental lemma for central elements in
  parahoric Hecke algebras*, author's preprint arXiv:0808.3426v3. The auxiliary
  places and trace comparison in §§8.1–8.4, pp. 44–48, including Remark 8.3.2 on
  the global constant on p. 46. `haines-2009-base-change-fl-central-parahoric`,
  `d5cb521318261b0bdc2a9026eb4333dff56e5aab33cc09d96c7e9f1eba6ff865`.
  [Author's preprint](https://arxiv.org/abs/0808.3426v3)
- **Kottwitz 1992**, *On the \(\lambda\)-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108, 653–665. The application of the fundamental
  lemma to (5.1) on pp. 661–663. `kottwitz-1992-lambda-adic-simple-shimura`,
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
