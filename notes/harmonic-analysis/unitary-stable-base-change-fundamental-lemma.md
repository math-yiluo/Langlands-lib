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
handles split \(M\), where the action on one summand and the multiplier identify
\(\mathrm{GU}(h)(F)\) with \(\mathrm{GL}_n(F)\times F^\times\). The isomorphism
respects the hyperspecials and the cyclic action. The \(F^\times\) factor uses
surjectivity of the unramified norm on units and the norm on valuations for the
Satake map. For a cyclic product, first convolve along the cycle as in S2.
S10–S13 treat the case where \(M\) is a field, and S14 uses both cases for the
chart statements. Residue characteristic \(2\) allows the same induced centre
and hyperspecial model.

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

Let \(H\) be an unramified connected reductive group, \(B=TU\) a Borel, \(K\) a
compatible hyperspecial subgroup, and \(\Lambda=T(F)/(T(F)\cap K)\). Write
\(I_H(\chi)=i_B^H\chi\) for complex smooth normalized induction and
\(W_\chi=\{w\in W:w\chi=\chi\}\) for the stabilizer on the **full** lattice
\(\Lambda\). Here \(\chi\) is unitary and unramified. Write \(\Phi_\chi^0\) for the
root directions where the rank-one Plancherel factor vanishes, and \(W_\chi^0\)
for the group generated by their reflections.

**Full \(R\)-group calculation.** Keys 1982, §§1–3, pp. 397–400, treats the
simply connected, almost simple semisimple case. The Knapp–Stein dimension
theorem gives \(\dim\operatorname{End}(I_H(\chi))=[W_\chi:W_\chi^0]\). The
complement \(R_\chi=\{w\in W_\chi:w(\Phi_\chi^{0,+})=\Phi_\chi^{0,+}\}\)
indexes the intertwiner basis, and the commuting algebra is \(\mathbb C[R_\chi]\)
in this unramified setting. See Silberger 1978, pp. 243–246, with the 1979
correction, and Keys 1987, §2, pp. 37–39.

For \(H=\mathrm{GU}(h)\) or one of its standard Levis, rational Bruhat
decomposition gives \(H(F)=B(F)D(F)\) for \(D=H_{\rm der}\). Restriction
identifies \(I_H(\chi)|_{D(F)}\) with \(I_D(\chi_D)\) for \(\chi_D=\chi|_{T\cap D}\),
with the same Borel modulus on \(B(F)\cap D(F)\). The derived induction is a
product of the inductions to the special unitary and restriction-of-scalars
special linear factors, or to split special linear factors in the split case.
The commuting algebra for \(H(F)\) is the subalgebra of
\(\operatorname{End}_{D(F)}(I_D(\chi_D))\) fixed under conjugation by \(T(F)\).
The centre acts by \(\chi|_{Z(H)(F)}\), so this conjugation action factors through
the adjoint image. Hilbert 90 makes \(H(F)\to H_{\rm ad}(F)\) surjective, as
required by Labesse's adjoint-type condition (1990, pp. 525–526). On the
common Weyl group, the rank-one factors use the same unipotent groups and
translations. The scalar root directions are the same for \(\chi_D\) and
\(\chi\), and \(R_\chi=R_{\chi_D}\cap W_\chi\). In the split type \(A\)
calculation the derived stabilizer can permute the parameter tuple up to a
common scalar. The full linear torus requires equality of tuples, hence
eliminates the nontrivial scalar shifts. In the inert even unitary case the
possible derived \(R\)-group generator flips one coordinate of value \(-1\).
It changes the full character on an element of odd multiplier valuation.
In odd unitary dimension the multipliable rank-one test already makes this
reflection scalar. These are the type \(A\) and \(C\) cases of Keys's list
(1982, pp. 399–400, 402), evaluated on the lattices below. The Library's
`Langlands.Shimura.KottwitzUnramified` chart gives the torus, `localCocharacters`,
`localWeylGroup` and `weylAct` as models. This route needs the dimension and
basis theorems, the relevant cases of the table, and the transport through
restriction and the adjoint action.

**Iwahori-fixed vectors.** For \(J\subset K\) an Iwahori, identify \(I_H(\chi)^J\)
with the principal-series module \(M_t\) for the affine Hecke algebra with
Bernstein lattice \(\Lambda\). Here \(t\) is the Bernstein torus parameter
corresponding to \(\chi\). For each positive root of Kato's reduced root system,
put \(x=t(t_\alpha)\) for its translation and \(Q,Q'\) for the labels of the
reflections \(s_\alpha,s_\alpha t_\alpha\). Write
\[
  \frac{e_\alpha(t)}{d_\alpha(t)}
   =\frac{(1-(QQ')^{-1/2}x^{-1})(1+\sqrt{Q'/Q}\,x^{-1})}{1-x^{-2}}
\]
in lowest terms in \(\mathbb C[\Lambda]\). Kato 1982, §1.13, p. 933, and
Theorem 2.2, p. 935, give the two simultaneous conditions for simplicity:
\(\prod_{\alpha>0} e_\alpha(t)e_\alpha(t^{-1})\ne 0\) and
\(W_t=\langle s_\alpha:d_\alpha(t)=0\rangle\), where \(W_t\) is the full
parameter stabilizer. In the unitary unramified case the numerator condition
holds after cancellation, and the denominator tests give the same reflections
as in the rank-one route below. To transport simplicity, every nonzero
submodule of \(I_H(\chi)\) has \(J\)-fixed vectors and \(I_H(\chi)\) is
generated by its \(J\)-fixed vectors. Use Casselman 1980, Propositions 2.1 and 2.4,
pp. 394–395, and Propositions 2.6–2.7, p. 396, and Borel 1976, Lemma 4.7, p. 248.
The Library has fixed-vector algebra machinery, for example
`Langlands.Shimura.LevelHecke.isSimpleModule_fixedVectors`. The main additions
would be the affine Bernstein presentation with the actual unequal parameters
and full lattice, the principal-series module identification, the transport
of simplicity, and Kato's criterion. Those additions still leave the lattice
stabilizer calculation.

**Rank-one intertwiners.** Harish-Chandra's spanning theorem gives
\(\operatorname{End}(I_H(\chi))\) as the span of the normalized operators for
\(w\in W_\chi\). They multiply projectively. For \(s_\beta\in W_\chi\), its
operator is scalar exactly when \(\mu_\beta(\chi)=0\), where
\(\mu_\beta(\chi)\) is proportional to the specialization of
\(\bigl(c_\beta(z)c_\beta(z^{-1})\bigr)^{-1}\). With hyperspecial normalization
the nonzero scalar acts as \(1\) on the spherical line. Take the nonmultipliable
root \(\beta\) in the given direction and \(z=\chi(a_\beta)\), with \(a_\beta\)
the translation from the simply connected rank-one group. Casselman's factor is
\[
  c_\beta(z)=
  \frac{(1-q_\beta^{-1}q_{\beta/2}^{-1/2}z)(1+q_{\beta/2}^{-1/2}z)}{1-z^2}.
\]
Thus the precise unitary scalar test is \(z=1\) if \(q_{\beta/2}=1\), after
cancelling \(1+z\), and \(z\in\{1,-1\}\) if \(q_{\beta/2}>1\). These values
give reflections in \(W_\chi\). The exact irreducibility criterion is
\(W_\chi=W_\chi^0\). Spanning and multiplication prove sufficiency, since
an admissible finite-length unitarizable induction is semisimple and its
scalar endomorphism algebra forces a single irreducible. The dimension theorem
gives necessity. See Casselman 1980, Remark 1.1, p. 390, and Theorem 3.1,
pp. 397–398, and Keys 1987, Theorems 2.1–2.2 and the intervening scalar test,
pp. 37–38. The Library's general-linear spherical fixed line and rank-one
integral in `Langlands.Representation.Unramified` give models. The needed
additions are the unitary normalized operators and spanning theorem at singular
parameters, the rank-one test, and the stabilizer computation. Only the
sufficiency implication is required for S6.

**Spherical Levi summand.** Let \(M\) be the standard Levi of the
absolute-value parameter \(\mu(\chi)\) in S7, and use \(\chi_u\) for the
unitary part of the possibly nonunitary parameter there. In Labesse 1990,
Proposition 8, pp. 525–526, the spherical subrepresentation maps by normalized
Jacquet restriction onto \(I_M(\chi_u)\otimes|\chi|\). Irreducibility of the
target turns the nonzero map from Frobenius reciprocity into a surjection.
Jacquet exactness then gives all \(W_M\)-indexed weights, with their
multiplicities. If \(I_M(\chi_u)\) is reducible, induction in stages and
the one-dimensional hyperspecial line put the spherical subrepresentation
in the induction of the unique spherical summand \(\tau\) of \(I_M(\chi_u)\).
By the Satake parameter and unitarity, \(\tau\) embeds in \(I_M(w\chi_u)\)
for each \(w\in W_M\). Reciprocity gives at least one of each **distinct**
\(w\chi\) in the spherical Jacquet module. The surjection to
\(\tau\otimes|\chi|\) supplies only the multiplicities of \(\tau\).

For the nontrivial unramified quadratic character of split \(\mathrm{SL}_2\),
the two summands each have one copy of the inducing weight. Indeed both
embeddings into the induction give the weight by reciprocity, and the two
Weyl indices account for its total multiplicity. Labesse's regular elementary
traces therefore agree on the two summands by Proposition 7, pp. 524–525,
while the hyperspecial unit has traces \(1\) and \(0\). Labesse's extraction of
spherical coefficients in S8 uses the full inducing-weight multiplicity in S7.
Labesse's Proposition \(9'\), p. 528, instead
requires coefficients constant on adjoint orbits. The Library has
`Langlands.Parabolic.normalizedJacquetExactness` and the general-linear
`Langlands.BaseChange.regularElementarySphericalTraceReplacement` with its
genericity hypotheses. The spherical-summand variant uses the existing
Jacquet arguments up to the distinct-weight assertion. An S8 proof from it
would still need a multiplicity or orbit argument with hypotheses appropriate
to the trace identity.

**Check on the similitude torus.** In the inert case, write \(x_i=v_M(a_i)\)
for one coordinate of each hyperbolic pair \((a_i,\nu/\overline{a_i})\) and
\(b=v_F(\nu)\). The Weyl group permutes the pairs and flips
\(x_i\mapsto b-x_i\). Even dimension allows arbitrary \(b\). In odd dimension
the middle entry satisfies \(a_0\overline{a_0}=\nu\), so \(b\) is even and the
coordinates \(x_i-b/2,b/2\) are integral. Let \(z_i\) be the character value
on the \(i\)-th unit translation at \(b=0\). The pair-root tests are
\(z_i/z_j=1\) and \(z_i z_j=1\). For a single-pair flip, the translation has
value \(z_i\). The test is \(z_i=1\) in even dimension and \(z_i=\pm1\) in
odd dimension, where the associated rank-one group of the simply connected
cover is unramified \(\mathrm{SU}_3\). After Weyl conjugation the entries
within each reciprocal class can be taken equal. Equal entries permit
permutations, and \(+1\) entries permit flips. In the even case a block of
\(-1\) entries permits only an even number of flips, since \(b\) is free.
A pair of these flips is the product of the reflections in the two pair
directions \(e_i-e_j\) and \(e_i+e_j\). In the odd case both sign blocks
permit the individual scalar flips. In the split case
\(H=\mathrm{GL}_n\times\mathbb G_m\), equal coordinate values give the
permutation stabilizer and the usual split rank-one tests.

In particular, for inert \(\mathrm{GU}(1,1)\) the full lattice has coordinates
\((x,b)\in\mathbb Z^2\). The character \(z^x\eta^b\) is fixed by the flip exactly
when \(z=1\), as evaluation at \((0,1)\) shows. This is the reduced rank-one
scalar value. On the unitary group the lattice has \(b=0\), and the quadratic
value \(z=-1\) is fixed by the flip with a nonzero Plancherel factor. This is
also the parameter on \(\mathrm{SU}(1,1)\simeq\mathrm{SL}_2\), since the
diagonal \(F^\times\) in the derived torus still has all integral \(x\).
Labesse's remark on p. 526 refers to this reducible special-linear series.

**Chosen route and statement forms.** Keep S6, using the rank-one sufficiency
argument with the following statements. The rank-one comparisons are those of
unramified groups and use residue cardinalities also at residue characteristic \(2\).

1. **Induced centre and the adjoint quotient.** For any unramified connected
   reductive \(H\) with induced centre \(Z\), every unitary unramified \(\chi\)
   on \(T(F)\) is the product of a unitary unramified character of \(H(F)\)
   restricted to \(T(F)\) and the pullback of a unitary unramified character of
   \(T_{\rm ad}(F)\). Hilbert 90 gives surjectivity of
   \(H(F)\to H_{\rm ad}(F)\) and \(T(F)\to T_{\rm ad}(F)\). Apply
   `Langlands.GroupScheme.inducedTorusQuotientPointSurjectivity` with \(Z\)
   as the full induced central kernel of each quotient.
   On unramified tori the valuation identifies the quotient by the maximal compact
   with \(X_*(T)^{\mathrm{Fr}}\), with section given by evaluation at a uniformizer.
   The sequence of these lattices for \(Z,T,T_{\rm ad}\) is exact since
   \(H^1(\Gamma,X_*(Z))=0\) for the finite unramified splitting group \(\Gamma\)
   and permutation lattice \(X_*(Z)\). In particular a character trivial on
   \(Z(F)\) descends as an unramified character of \(T_{\rm ad}(F)\).
   The invariant lattice of \(Z\) maps to a finite-index sublattice of the
   invariant lattice of \(H/H_{\rm der}\), because the map on tori is an
   isogeny. Extend the character of that sublattice to the cocentre lattice,
   using a real logarithm of its unitary values on a basis. The resulting
   character of \(H(F)\) cancels the central character by twisting. The
   twisted induction inflates from the adjoint induction, by equality of the
   unipotent groups and moduli. The stabilizers and rank-one tests agree under
   this twist and quotient.
   See Labesse 1990, pp. 525–526, for the adjoint condition, and Li 1992,
   Corollary 2.6, p. 754, for irreducibility on the almost simple adjoint factors.

2. **Scalar tests and stabilizer generation.** For unramified connected
   reductive \(H\), the normalized self-intertwiners at unitary unramified
   \(\chi\) span the commuting algebra, multiply projectively and satisfy
   the rank-one scalar test above. Use Keys 1987, §2, pp. 36–38, and the factors
   of Casselman 1980, pp. 390, 397–398. For semisimple adjoint \(H\),
   \(W_\chi\) is generated by its scalar reflections. In the adjoint
   case the restrictions of one absolute simple root per Frobenius orbit
   give a basis of the split torus character lattice. They are the simple
   roots of the reduced system \(\Phi_{\rm nd}\) of nondivisible relative roots,
   with root lattice \(Q(\Phi_{\rm nd})\). Thus \(\Lambda\) is its dual lattice.
   For a simple root \(a\) of this system the rank-one translation is the
   sum of the absolute simple coroots in its orbit, up to orientation. For
   an orthogonal orbit this is \(a^\vee\) and the rank-one group is a
   restriction of scalars of \(\mathrm{SL}_2\). An orbit meeting an adjacent
   pair in the folding of \(A_{2r}\) has translation \(a^\vee/2=(2a)^\vee\)
   and unequal rank-one labels from a restriction of scalars of
   \(\mathrm{SU}_3\), with \(q_{\beta/2}>1\) at the hyperspecial vertex.
   Consequently both tests read \(\chi(a^\vee)=1\) in the reduced system,
   including the Weyl conjugates of simple roots. See Tits 1979,
   §§1.10–1.11, pp. 36–38, and §1.15, pp. 40–43, and Li 1992,
   Lemmas 2.4–2.5, pp. 752–754.

   Write the unitary character as the exponential of a point \(v\) in
   \(Q(\Phi_{\rm nd})\otimes\mathbb R\) modulo the root lattice.
   The stabilizer of \(v\) in \(Q(\Phi_{\rm nd})\rtimes W\) projects
   isomorphically to \(W_\chi\). This affine Weyl group of the dual root
   system has point stabilizers generated by reflections in the hyperplanes
   \(\{u:\langle u,a^\vee\rangle=k\}\) containing \(v\), for integers \(k\).
   Their linear parts give exactly the desired generators. Use the Library's
   `Langlands.Geometry.Building.AffineRootSystem.mem_closure_pointReflections_of_apply_eq`
   for the affine step, with Kaletha–Prasad 2023, Lemma 7.4.7, pp. 256–257.

3. **Irreducibility and separation.** For \(H\) as in item 1, the adjoint
   calculation gives \(W_\chi=W_\chi^0\), so \(I_H(\chi)\) is irreducible.
   The full centre of a standard Levi is induced as well.
   Its character lattice extends \(X^*(Z)\) by the lattice of the omitted
   absolute simple roots, a permutation lattice. Such an extension splits
   under the finite splitting group since \(H^1\) of each basis stabilizer
   with coefficients in the permutation kernel vanishes. In the similitude
   case the centres are explicitly those of the general linear factors and
   the remaining similitude factor or free multiplier torus. This covers \(G\), its Levis
   and their unramified scalar extensions, including split factors of an
   étale product. The torus case has trivial Weyl group.

   S7 then gives the full \(W_M\)-indexed multiset in the spherical Jacquet
   module and exhausts the copies of \(\chi\) there. For invariant
   parameters use the cyclic Jacquet filtration with its Weyl labels and
   the extension acting as \(1\) on the spherical line. In the trace, a
   permuted orbit of length greater than one contributes zero, and the
   spherical calculation retains the fixed labels. S8 applies this
   separating coefficient on the regular norm torus with the base
   coefficients grouped by their common norm pullback. These are the
   interfaces of Labesse 1990, Propositions 7, 8, \(7'\) and 9,
   pp. 524–528, for the normalized ordinary and twisted traces.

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
use S9a and the elliptic criterion in the appropriate Levi.

**Source and inputs.** Labesse 1999, Proposition 2.5.3, pp. 61–62, Lemme 3.7.1,
pp. 90–91, and Proposition 3.7.2 and its remark, p. 91. For the class description
use the U5 Gram and twisted-centralizer data, and the field-algebra model
`Langlands.BaseChange.isNorm_iff_centralizerAlgebra_product` in
`Langlands.BaseChange.RegularNormCentralizerAlgebra` for the general linear group.
S13 uses the vanishing to complete S1. The local abelianization argument includes
residue characteristic \(2\).

### S9a. Normalized constant terms and regular descent to Levis

**Statement form.** Let \(P=M'U\) be a standard parabolic over \(F\), with
standard Levi \(M'\) and unipotent radical \(U\). Give \(K\), \(K\cap M'(F)\)
and \(K\cap U(F)\) volume one in their respective groups. For a compactly
supported locally constant function on \(G(F)\), set
\[
 f^{(P)}(m)=\delta_P(m)^{1/2}
     \int_{U(F)}\int_K f(k^{-1}mu k)\,dk\,du,\qquad
 \delta_P(m)=|\det(\operatorname{Ad}(m)\mid\operatorname{Lie}U)|_F .
\]
If \(\gamma\in M'(F)\) is regular semisimple in \(G\), its centralizer is the
same in \(G\) and \(M'\). Use the same centralizer Haar measure in both
quotients. With
\[
 D_{G/M'}(\gamma)=
    \det(1-\operatorname{Ad}(\gamma^{-1})\mid
              \operatorname{Lie}G/\operatorname{Lie}M'),
\]
the unnormalized orbital integrals satisfy
\[
 O^G_\gamma(f)=|D_{G/M'}(\gamma)|_F^{-1/2}\,
                  O^{M'}_\gamma(f^{(P)}) .
\]
For the \(\sigma\)-stable parabolic over \(L\), use the volume-one measures
on the upper hyperspecial subgroups and the upper modulus \(\delta_{P(L)}\).
In the twisted formula, \(\phi^{(P)}\) is the corresponding constant term
with \(k^{-1}mu\,\sigma(k)\) in the integrand. If
\(\delta\in M'(L)\) has regular norm class \(\gamma\) in the Levi, the
twisted centralizer is the same in \(G\) and \(M'\). With the same twisted
centralizer Haar measure in both quotients, the formula is
\[
 \operatorname{TO}^{G}_{\delta,\sigma}(\phi)
   = |D_{G/M'}(\gamma)|_F^{-1/2}
       \operatorname{TO}^{M'}_{\delta,\sigma}(\phi^{(P)}) .
\]
The twisted Jacobian on the unipotent radical uses the determinant over
\(F\) of \(\sigma-\operatorname{Ad}(\delta^{-1})\) on
\(\operatorname{Lie}U(L)\). Its absolute value is
\(|D_{G/M'}(\gamma)|_F^{1/2}\delta_{P(L)}(\delta)^{-1/2}\).
The formula uses the norm class in \(M'\) to evaluate the relative
discriminant. For cyclic products the determinant calculation uses the
cyclic composition of the linear maps on the factors of \(L\).

For spherical \(\phi\), the twisted and ordinary compact averages agree in
the upper constant term by bi-invariance. The normalized constant terms are
spherical for the Levi hyperspecials. The Levi contains the same standard
torus as \(G\), and transitivity of normalized constant terms identifies the
Satake transforms of the two constant terms with the corresponding
transforms for \(G\). The torus norm is the same for \(M'\) and \(G\), giving
\[
 \operatorname{IsNormPair}^{G}(f,\phi)\ \Longrightarrow\
   \operatorname{IsNormPair}^{M'}(f^{(P)},\phi^{(P)}).
\]

**Use in S1.** For a nonelliptic regular \(\gamma\), the centralizer of the
maximal \(F\)-split subtorus of \(G_\gamma\) is a proper Levi in which
\(\gamma\) is elliptic. Conjugate the Levi to a standard one. The rational
classes in the selected stable class in \(M'\) map bijectively to those
in the stable class in \(G\) by injectivity of
\(H^1(F,M')\to H^1(F,G)\). Every twisted class in the regular ambient norm
fibre has a representative in \(M'(L)\) with norm stably conjugate in \(M'\)
to \(\gamma\), and the twisted cohomology comparison identifies the two
fibres of classes. Thus both sums descend with the same relative
discriminant factor. Apply the elliptic identity in the proper Levi at a
norm and the Levi's off-norm vanishing when the fibre is empty.

**Source and inputs.** Clozel 1990, Lemma 2.12 and its proof, pp. 267–268,
and §6.3, pp. 291–292, give the regular Levi reduction. Clozel's reference
[24], identified on p. 301, is Kottwitz 1980, *Orbital Integrals on
\(\mathrm{GL}_3\)*, §8, pp. 374–383. Lemma 8.4 on p. 375 gives constant
term compatibility for \(\mathrm{GL}_3\), and Lemma 8.5 on pp. 375–376
computes the twisted descent and its Jacobian. The retained journal scan is
`/home/taskhub/central-library/Kottwitz--Orbital integrals on GL3--1980.pdf`.
The general descent formulas with hyperspecial
level are the case of one parabolic–compact double coset in Haines 2009,
§§4.3–4.4, pp. 22–24, especially (4.4.4)–(4.4.5). The identification of
the norm and class fibres uses §§4.1–4.2, pp. 20–21. Equation (3.3.2) and
Corollary 3.3.2, pp. 16–17, give the constant term normalization and
its compatibility with base change. For cyclic products use the cycle norm
of Arthur–Clozel 1989, Chapter I, §5, pp. 48–49.

### S10. Global realization on an anisotropic inner form

**Statement form.** Let the unramified quadratic algebra at the prescribed place
be a field. Given the local Hermitian similitude group and the cyclic unramified
étale algebra of degree \(l\) with generator from S1, realize them at a place
\(v_0\) of a totally real number field \(k\). Take a CM quadratic extension
\(M/k\) and a degree-\(n\) central division algebra \(B/M\) with an involution of
the second kind. For its similitude group \(G\) take the definite signature
at every real place. Take a totally real cyclic field \(L/k\) of degree \(l\)
with a generator \(\sigma\) realizing the specified action at \(v_0\), and write
\(\widetilde G=\operatorname{Res}_{L/k}G_L\). At another finite place \(v_1\),
require \(M/k\) inert, \(G\) unramified quasi-split, and \(L_{v_1}/k_{v_1}\)
an unramified field extension of degree \(l\). Require \(L\) split wherever
\(G\) is away from its quasi-split form, in particular at a CM-split place
\(v_D\) with Brauer invariants \(1/n,-1/n\) at the two places of \(M\).
Division at the places above \(v_D\) persists over \(ML\). Allow additional
completely split places for cyclic-product tests. The two adelic quotients
by rational points and the positive diagonal scalar subgroups are compact.
Require weak approximation for \(G(k)\) and \(G(L)\) at the finite test places.

**Construction.** Obtain \(k\) by approximating a monic polynomial with distinct
real roots and a separable polynomial with the prescribed irreducible factor
over \(\mathbb Q_p\). Impose irreducibility by an Eisenstein condition at a
different prime. For \(p=2\) prescribe two distinct irreducible factors giving
isomorphic completions, one for \(v_0\) and one for a spare dyadic place. Choose
\(M\) by squareclass approximation, with totally negative defining squareclass,
the specified unramified quadratic field at \(v_0\), inert unramified at
\(v_1\), and split at the division and parity places.

For \(n=2m\), the real signatures contribute \([k:\mathbb Q]m\) to the
parity of the involution invariants, and the division place contributes \(1\).
Use another CM-split finite place \(v_P\), with \(L\) split there, whose Brauer
residue \(a_{v_P}\in\{0,1\}\) is \(1+[k:\mathbb Q]m\) modulo \(2\). The pair
of invariants there is \(a_{v_P}/n,-a_{v_P}/n\). With quasi-split profiles at
the other finite places this meets the even-rank product condition. In odd
rank the local profile realization permits these choices without a parity
condition. Use the local profile realization for the algebra and involution,
and match the prescribed unramified model at \(v_0\).

For \(L\), prescribe local characters valued in \(\mu_l\). At \(v_0\) the
specified Frobenius image describes the field factor and its action, including
when the algebra is a product. At \(v_1\) prescribe an unramified character of
order \(l\). Prescribe trivial characters at the real places and the finite
splitting places. In the Grunwald–Wang special case the exceptional set consists
of dyadic places where the relevant cyclotomic extension has local degree four.
Choose all prescribed finite places besides \(v_0\) of odd residue characteristic.
If the exceptional set contains \(v_0\), it also contains the spare place, which
is left free. A nonempty exceptional set thus always has an unprescribed place.
For an empty exceptional set the compatibility product is vacuous. The
character extension has exact order \(l\) and gives totally real \(L\).
In particular \(M\) and \(L\) are disjoint over \(k\).

For weak approximation, the Cayley chart gives weak approximation in the
unitary kernel of the multiplier. In odd rank the reduced determinant norm
equation forces every local multiplier to be a scalar norm, so approximate the
scalar and unitary factors separately. In even rank every totally positive
rational multiplier \(\lambda\) lifts. Use the cocentre point
\((\lambda^{n/2},\lambda)\) in the reduced determinant and multiplier
coordinates. It lifts locally by triviality of finite-place \(H^1\) for the
special unitary group and by positivity at the real places. Its fibre is a
torsor under the special unitary group and the Hasse principle gives a rational
lift. Approximate the local multipliers by such a \(\lambda\), using local
sections of the multiplier near the test points, and then approximate in the
unitary kernel. The same argument applies over \(L\). Compactness modulo the
positive scalar subgroup follows from division and the anisotropy of the
quotient by the split centre, over both \(k\) and \(L\).

**Source and inputs.** Clozel 1990, §6.3, pp. 292–294, and Labesse 1990, §6,
pp. 528–529, give the globalization strategy. Haines 2009, §8.1 and footnote 5,
p. 44, distinguish the inert stabilizing place from the completely split test
places. The profile condition uses Clozel 1991, §2.1, (2.2)–(2.3), pp. 102–105,
and `Langlands.Shimura.FiniteUnitary.unitaryLocalProfileRealization` in
`Langlands.Shimura.Unitary.UnitaryLocalProfileRealization`. The division-algebra
model and compact quotient argument are in Clozel 1991, §4, pp. 122–126, and
`Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre` identifies the split
component and proves anisotropy in the Library. The character extension uses
Artin–Tate, Chapter X, Theorems 1 and 5, pp. 75 and 80. For the special unitary
Hasse and local inputs use the simply connected cases of Labesse 1999, §§1.6
and 1.9, pp. 30–35 and 46–48, and Theorem 2.6.3, pp. 64–66.

### S11. Tests and the two simple trace formulas

**Statement form.** Use product Haar measures on the adelic groups and let
\(A\) and \(\widetilde A\) be their positive diagonal scalar subgroups. In each,
\(r>0\) has measure \(dr/r\) and has trivial finite components. The generator
fixes \(\widetilde A\). Write \(f^1,\phi^1\) for the central averages of the
full tests \(f,\phi\) on the norm-one sections, with Haar measures disintegrated
by these positive-centre measures. The rational points lie in the norm-one
subgroups.

- At \(v_0\) start with all regular elementary pairs from S3. Fix a common
  Iwahori level there and keep all outside tests fixed during trace replacement.
- At \(v_1\) take a pair of regular elliptic bumps on the ordinary group and
  the twisted norm preimage. On each regular stable fibre, the ordinary orbital
  integrals are constant across its rational classes, and the twisted ones are
  constant across the rational twisted classes. Divide a common desired stable
  orbital value by the respective fibre sizes to obtain the two constant values.
  A small regular parameter neighborhood has conjugacy charts on each of its
  finitely many local sheets.
  Submersion there supplies compactly supported bumps with the prescribed
  orbital values, using transported Haar measures. One can start inside the
  norm locus with \(\delta\) in a local elliptic torus over \(k_{v_1}\), chosen
  so that \(N_\sigma\delta=\delta^l\) is regular. For extraction take a pair
  nonzero at the selected elliptic norm. The elliptic regular support at
  \(v_1\) also serves as the regular cutoff.
- At the other finitely many exceptional places take local regular matched
  bumps near chosen norms. Keep a completely split place, which can be \(v_D\),
  for isolating a single rational stable class by its regular parameter.
  At a completely split place multiply the cyclic coordinates and transfer by
  convolution. Use the units of S2 at the good places.

**Archimedean tests and finite spectra.** Write
\(G(k\otimes\mathbb R)=B_k^+\times K_\infty\), where
\(B_k^+=(\mathbb R_{>0})^{[k:\mathbb Q]}\) acts through scalar matrices
and \(K_\infty=\prod_{v\mid\infty}\mathrm U(n)_v\). The positive square root
of the multiplier gives this product. Write \(B_L^+\) and \(\widetilde K_\infty\)
for the corresponding factors over \(L\), with the compact factors cyclically
permuted above each real \(v\). At fixed finite levels, central totally positive
units congruent to \(1\) in those levels act trivially on the quotient at that
level. Their images in \(B_k^+/A\) and \(B_L^+/\widetilde A\) are full lattices
in logarithmic coordinates. Take a \(\sigma\)-invariant level upstairs and unit
lattices with the upper lattice norm contained in the lower lattice. This can
be arranged by passing to a finite-index subgroup of the upper units. Dividing
by the lattices gives compact scalar tori \(C_k^+,C_L^+\), with surjective norm
map \(C_L^+\to C_k^+\). There are \([k:\mathbb Q]-1\) scalar directions downstairs
and \([L:\mathbb Q]-1\) upstairs. These compact tori act at the fixed levels
on the quotients used by the trace formulas.

For a character \(\chi\) of \(C_k^+\) and an irreducible compact type
\(\tau=\bigotimes_v\tau_v\) of \(K_\infty\), use a compactly supported smooth
scalar lift of the Fourier projector, whose pushforward to \(C_k^+\) is
\(\overline\chi\) for probability Haar measure. Tensor it with the central
compact-group character projector for \(\tau\). Upstairs use a lift of the
conjugate of \(\chi\circ N\) and the repeated compact types \(\tau_v\) in each
cycle. The base scalar test is the pushforward of the upper one under the
archimedean norm, with compatible Haar measures. On the compact factors the
cycle convolution of repeated character projectors is the base projector.
More generally, an upper character outside the norm pullbacks has zero
lower pushforward on the compact scalar tori, so its matched lower test acts
by zero at the fixed level. Upper compact types that change under the cycle
permutation have zero twisted trace.

There are finitely many double cosets modulo the entire real group and the
fixed finite level. Indeed this subgroup is open and the adelic quotient is
compact. Each orbit of the real group at that level is a quotient of the
compact group formed from the corresponding scalar torus and compact factors.
Peter–Weyl and torus Fourier analysis therefore give finite dimension for each
fixed compact type and scalar character. Each of the projected test pairs
has finite spectral sums, including the identity with zero base operator in
an upper sector outside the norm pullbacks. These are the identities used in
S8. The scalar projector lifts can be made convolutions by taking a lift of
the conjugate character and convolving it with itself. For general smooth
matched archimedean tests, decompose into the same sectors. On a repeated
compact type the trace of the cyclic permutation composed with a tensor
product of operators is the trace of their product. After division by the
dimension of the base compact type, this supplies the same scalar multiplier
of the projected trace on each side. Fourier inversion and Peter–Weyl
reassemble the projected identities by trace-class summation.

**Trace-formula inputs.** Apply
`Langlands.TraceFormula.groupSchemeCompactQuotientTraceFormula` and
`Langlands.TraceFormula.groupSchemeSimpleTwistedTraceFormula` with trivial
character on the positive split centres. Use the scalar homomorphism in
`positivePointMap`, check the finite-index condition on restriction of rational
characters, and use the product disintegration on the norm-one sections.
For the ordinary convolution input use the finite-level idempotent and the
archimedean convolutions, with finite sums of convolutions for general smooth
tests. On the compact quotients the two convolution factors are
Hilbert–Schmidt. This gives trace class, also after composing with the unitary
operator induced by \(\sigma\). For the projected tests one also has finite
rank. For each formula, a compact fundamental set and compact support of the
central average bound the rational elements appearing in the kernel by a
compact subset of a discrete rational group. Take one representative of each
of the resulting ordinary or twisted conjugacy classes. Each is regular by the
cutoff at \(v_1\). For twisted regular elements, the local class description
gives closed local orbits. An adelic limit is therefore locally conjugate to
the original element, and its characteristic-zero stable norm parameter agrees
with that of the original element at every place. At almost all finite places
both elements are integral and this common parameter, including the reduced
characteristic polynomial and the multiplier, has regular semisimple reduction.
The reduced elements are geometrically twisted conjugate. The conjugator
torsor under the smooth regular twisted centralizer has a residue-field point
by Lang's theorem for its connected special fibre. Smooth lifting gives an
integral twisted conjugator. The local conjugators then assemble adelically.
Removing the positive diagonal scalar from the conjugator preserves twisted
conjugacy, giving closed orbits in the norm-one subgroup.
The ordinary and twisted centralizers are tori with compact rational quotient
modulo the positive split component. Use the disintegrated compatible Haar and
counting measures of the two formulas. These checks yield the finite geometric
sums with finite centralizer volumes and integrable orbit functions.

**Source and inputs.** The constant orbital-value condition is Clozel 1990,
Lemma 6.5(a), p. 289. The regular charts and isolation of a class use the
argument of pp. 293 and 295. The integral orbit argument uses the norm parameter
of Kottwitz 1982, Proposition 5.7, pp. 804–805, and Lang 1956, p. 557. For
the related ordinary argument see `Langlands.TraceFormula.AdelicRegularConjugacy`.
For the split convolution use Arthur–Clozel 1989,
Chapter I, §5, pp. 48–49. The separation of archimedean spectra in Clozel 1990,
pp. 294–295, and Labesse 1990, pp. 528–529, here uses the positive log section
of `Langlands.Global.AdelicLogSection` and Fourier inversion on the scalar tori
as in `Langlands.HarmonicAnalysis.TorusFourierInversion`. The two proved formulas
are in `Langlands.TraceFormula.GroupSchemeCompactQuotientTraceFormulaProof` and
`Langlands.TraceFormula.GroupSchemeSimpleTwistedTraceFormula`.

### S12. Rational classes above an adelic norm class

**Statement form.** Index the two finite regular geometric sums by ordinary
rational stable classes. For a regular twisted rational element \(\delta\), its
ordered norm generates a degree-\(n\) field over \(ML\) in \(B_{ML}\). On this
field \(\operatorname{Ad}(\delta)\sigma\) has order \(l\) and preserves the
involution and the norm element. Descend to a field \(P\) over \(M\) with
involution fixed field \(K\), so \(P=KM\) and \([K:k]=n\). At places where
\(L\) splits the cyclic-product norm gives a local embedding with involution. At
the other places use local stable norms in the quasi-split group, with the
cycle reduction if there are several field factors. The local-global
embedding theorem gives an embedding of \(P\) with involution into \(B\).
The norm element then gives a rational stable class of multiplier
\(N_{L/k}\nu(\delta)\).

For a rational regular class \(\gamma\), the same fields \(P,K\) come from
its centralizer in \(B\). The regular centralizer torus \(T\) has coordinates
\((x,\lambda)\) with \(N_{P/K}x=\lambda\). Write \(J=G/G_{\mathrm{der}}\)
and \(\widetilde J=\operatorname{Res}_{L/k}J_L\). Under reduced determinant and
multiplier, \(J\) has coordinates \((z,\lambda)\) with \(N_{M/k}z=\lambda^n\).
In odd rank \(J\simeq\operatorname{Res}_{M/k}\mathbb G_m\), using
\(z\lambda^{-(n-1)/2}\). In even rank \(J\simeq\mathbb G_m\times
\operatorname{Res}^{1}_{M/k}\mathbb G_m\), using \(\lambda\) and
\(z\lambda^{-n/2}\). The ambient Hasse kernels for \(G\) and \(\widetilde G\)
are trivial. Use the cyclic Hasse norm theorem for the cocentres and the
Hasse principle for the simply connected special unitary groups. In even rank
one can choose a rational multiplier with prescribed real signs to adjust
any real cocentre boundary classes in \(H^1\) of the special unitary group.

**Cohomology and rational lifts.** The exact sequence with kernel \(T\) uses
\[
 \operatorname{Res}_{P/k}\mathbb G_m\times\mathbb G_m
      \longrightarrow \operatorname{Res}_{K/k}\mathbb G_m,
 \qquad (x,\lambda)\longmapsto N_{P/K}x/\lambda .
\]
It identifies \(H^1(k,T)\) with \(K^\times/(N_{P/K}P^\times\cdot k^\times)\),
with the analogous formula for the local étale algebras. For a torus \(U\)
write \(\mathcal C_U=U(\mathbb A_{\bar k})/U(\bar k)\), using adeles over
\(\bar k\) as the direct limit over finite extensions. For a number field \(E\)
write \(C_E\) for its idèle class group. The same sequence on adelic class
modules gives
\[
 H^1(k,\mathcal C_T)
   = C_K/\bigl(N_{P/K}C_P\cdot C_k\bigr)
   \simeq \mathbb F_2/n\mathbb F_2 .
\]
The induced multiplicative tori have trivial first cohomology on the class
modules by Hilbert 90 and Brauer–Hasse injectivity. In the displayed quotient
the quadratic Artin map identifies \(C_K/N_{P/K}C_P\) with \(\mathbb F_2\).
Restricting the norm sign to idèles from \(k\) multiplies the \(M/k\) sign
by \([K:k]=n\). In even rank the map to \(H^1(k,\mathcal C_J)\) is the identity
of signs. Indeed the map of norm equations is induced by \(N_{K/k}\), since
\[
 N_{M/k}\bigl(N_{P/M}x\cdot\lambda^{-n/2}\bigr)
   =N_{K/k}\bigl(N_{P/K}x/\lambda\bigr).
\]
On \(H^1(k,\mathcal C_{\widetilde J})\) the map from \(H^1(k,\mathcal C_T)\)
then uses restriction to \(L\), multiplying the quadratic sign by \(l\).
In odd rank all these obstruction groups are trivial.

For an ordinary adelic class in the stable class of \(\gamma\), its local
cocycles give an obstruction in \(H^1(k,\mathcal C_T)\). For a twisted adelic
class with stable norm \(\gamma\), choose a lift of \(\gamma\) in
\(\operatorname{Res}_{L/k}T_L(\bar k)\) by the torus norm and a twisted
conjugator to it over \(\mathbb A_{\bar k}\). For each Galois element the
coboundary of the conjugator is a product of an adelic point of \(T\) and a
geometric point of \(\operatorname{Res}_{L/k}T_L\). The first factors modulo
\(T(\bar k)\) give the obstruction cocycle of Clozel, (6.6)–(6.11). This
construction works for an adelic norm fibre before choosing any rational
representative in it. The images of the two obstructions in the respective
ambient cocentre class-module cohomology vanish by the coboundary construction.
Thus the ordinary obstruction is zero, while the twisted one lies in a
cyclic group of order \(e=\gcd(2,n,l)\), the kernel of the map to
\(H^1(k,\mathcal C_{\widetilde J})\).

An adelic class lifts to a rational class exactly when its obstruction
vanishes. Use the rational cocycle test and the ambient Hasse kernels for
this criterion. Every class with a lift has exactly
\(m(T)=|\ker^1(k,T)|\) rational lifts up to rational conjugacy, or twisted
conjugacy on the upper side. Here \(\ker^1\) denotes the everywhere locally
trivial subgroup of \(H^1\). Starting from a rational lift, changing a local
class acts through the kernel of the local map from \(H^1(k_v,T)\) to ambient
\(H^1\). The rational lifts over the same adelic class then differ by
\(\ker^1(k,T)\), whose elements all satisfy the ambient condition.

**Cancellation and weights.** The nontrivial case is \(2\mid n\) and
\(2\mid l\). At \(v_1\) the local CM field is contained in \(L_{v_1}\), so the
upper cocentre has trivial \(H^1\). The finite-place simply connected input
there makes the full \(H^1(k_{v_1},T)\) act on the local rational twisted fibre.
In the norm description, a cohomology class is represented by one quadratic
norm class for each factor of \(K\otimes_k k_{v_1}\), modulo diagonal scalars.
The sum of their local Artin signs is the variation of the global obstruction.
The diagonal scalars contribute \(n\) times the local \(M/k\) sign, which
vanishes modulo \(2\). Ellipticity gives a factor for which the quadratic
algebra is a field, so the sum of signs is onto. This gives injectivity of the
obstruction characters on restriction to the local rational fibre. It is the
same assertion for the ordinary obstruction with its trivial group. The two
cosets of the kernel of the local sign map have equal size, and the twisted
orbital value is constant on the fibre by S11. The nontrivial sign therefore
sums to zero, including any initial sign of the selected adelic class. The
surviving indicator averages are \(1\) and \(1/e\) on the two sides. Any
nonzero adelic contribution can be translated to a class with a rational
lift while preserving its orbital value and the components away from \(v_1\).
This reduces finiteness of the unrestricted support to the finite rational
support and the finite local fibre at \(v_1\). At a definite real place both
local rational fibres are singletons.

Give \(T(\mathbb A_k)\) and the corresponding twisted centralizer one
transported Haar measure. Their rational quotient volumes \(V_1(T)\) and
\(V_\sigma(T)\) modulo the positive split centres are equal, since the
centralizer isomorphism sends the scalar \(r\) to the scalar \(r\). The
weights multiplying the unrestricted stable sums of \(f^1,\phi^1\) are
\[
 W_1(T)=m(T)V_1(T),\qquad
 W_\sigma(T)=m(T)V_\sigma(T)/e .
\]
The twisted-over-ordinary ratio is \(1/e\). If the adelic twisted fibre is
empty, the twisted sum is empty. For the locally matched pairs an empty
fibre also gives zero on the ordinary side, by local matching and the integral
unit matching used to assemble the restricted product at good places.

**Source and inputs.** For the class description and centralizer transports
use Kottwitz 1982, §3, pp. 788–789, and Proposition 5.7 and Lemma 5.8,
pp. 804–806. The rational norm representative uses Labesse 1999, Theorem
2.4.2, p. 56, and Prasad–Rapinchuk, Theorem 4.1, preprint p. 13. Clozel 1990,
(6.6)–(6.19), pp. 285–290, gives the cocycles and the local variation argument.
The twisted indicator in (6.14) and (6.17), pp. 288–289, and the ordinary
indicator in (6.22), p. 291, each give the reciprocal of their obstruction
order. Dividing the twisted weight by the ordinary weight gives the ordinary
obstruction order divided by the twisted order, hence \(1/e\) here. The
index displayed in (6.21), p. 291, and in Haines 2009, Remark 8.3.2, p. 46,
is the reciprocal of this weight ratio. Haines 2009, Lemma 8.4.1, p. 48,
gives the local cancellation argument. The arithmetic realization here uses
`Langlands.ClassFieldTheory.Global.quadraticIdeleNormObstruction_eq_one_iff`
and `Langlands.ClassFieldTheory.Global.cyclicHasseNorm`. The quadratic
unitary calculation in
`Langlands.Shimura.HarrisClozel.exists_sum_fibre_twistedOrbitalTerm_eq_half`
in `Langlands.Shimura.Unitary.HarrisClozelFibreGeometricSum` is a model for
this use of sign translation and the rational norm criterion.

### S13. Comparison, extraction and calibration

**Statement form.** For the elementary pairs of S11, use the two finite regular
sums and S12. Under the ordered norm the positive scalar \(r\) on the upper
side goes to \(r^l\) on the lower side. This norm respects the norm-one
sections by the tower law for adelic absolute values. In the central
averages, substitution \(r\mapsto r^l\) contributes \(1/l\) to the upper
side. Thus with the specified measures the full-test operators on the
positive split-centre quotients satisfy
\[
 \operatorname{tr}(R(\phi)I_\sigma)
   = c\,\operatorname{tr}(r(f)),\qquad
 c=\frac{1}{l}\frac{W_\sigma(T)}{W_1(T)}
   =\frac{1}{l\,\gcd(2,n,l)} .
\]
This scalar is independent of the tests and the class. Vary the elementary
pairs at \(v_0\) with outside tests fixed. Fix a compact type and a scalar
Fourier character as in S11 and use the common Iwahori level at \(v_0\) to
obtain finite spectral sums. Use S8 in each projected identity, including
upper sectors with zero lower operator. Fourier and compact-type reassembly
give the comparison with \((b\phi_{v_0},\phi_{v_0})\) and the matched smooth
archimedean tests.

For extraction, approximate a given elliptic local regular norm lift at
\(v_0\) by a rational twisted element using S10, simultaneously keeping its
norm regular elliptic at \(v_1\). Descend its norm to a rational stable class
as in S12. Choose the matched outside tests with nonzero orbital factors
on that class. Shrink the regular parameter support at the completely split
cutoff place to isolate the class in the finite geometric sums. The stable
class parameters are rational and their map to parameters at that place is
injective. Use the trace comparison for those tests and divide by the common
nonzero outside factors and the central and rational-class weights. The
Haar conversion at \(v_0\) can differ from volume-one normalization by a
scalar from the group Haar measures, with the centralizer measures common
under transport. Calibrate this conversion on a nonzero matched unit pair.
Take a regular elliptic torus lift near the identity whose norm and lift lie
in the respective hyperspecial levels. S2 fixes the volume-one factor to
\(1\). Weak approximation and regular continuity give the elliptic identities
at all local regular norms, including at a prescribed dyadic place. Normalized
constant terms and descent to the corresponding Levis in S9a give the
nonelliptic regular identities. S9 gives the vanishing off norms.

**Source and inputs.** The comparison and separation are in Clozel 1990,
(6.23), p. 294. The coefficient here uses the ratio from (6.14), (6.17)
and (6.22) derived in S12, together with the scalar Haar factor computed above.
Use Lemma 6.7 and regular constancy, pp. 291–292, and the neighborhood and
extraction argument on p. 295 at norms.
The trace replacement is Labesse 1990, Proposition 9, pp. 527–528, with the
global argument on pp. 528–529. Haines 2009, §§8.1–8.4, pp. 44–48, gives the
auxiliary-place and calibration strategy. Clozel 1991, Lemma 4.6,
pp. 125–126, treats the quadratic unitary comparison. S14 uses the resulting
relative-place matching from S1.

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
- **Global scalar.** In S12 the ordinary weight is \(m(T)V_1(T)\), and the
  twisted weight is \(m(T)V_\sigma(T)/\gcd(2,n,l)\), with equal transported
  volumes. The test averages use \(dr/r\) on both positive scalar centres.
  The norm on those centres contributes \(1/l\), so the coefficient of the
  ordinary trace in S13 is \(1/(l\,\gcd(2,n,l))\). The nonzero unit comparison
  in S13 fixes the conversion to the local volume-one orbital measures.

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

- **Kottwitz 1980**, *Orbital Integrals on \(\mathrm{GL}_3\)*, Amer. J. Math.
  102, 327–384. Section 8 on pp. 374–383, constant term compatibility in
  Lemma 8.4 on p. 375, and twisted descent in Lemma 8.5 on pp. 375–376.
  `kottwitz-1980-orbital-integrals-gl3`,
  `2934818b98540af9c9fbb73c14b4f4902a471a1e7ae335e2fe7c0697ca8e0944`.
  [Journal article](https://doi.org/10.2307/2374243)
- **Kottwitz 1986**, *Base change for unit elements of Hecke algebras*, Compositio Math.
  60, 237–250. Matching on pp. 237–239, §1 on pp. 239–244, the torus description in
  §2 on pp. 244–245, and the central reduction in §4 on pp. 249–250.
  `kottwitz-1986-base-change-unit-elements`,
  `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
  [Numdam](https://archive.numdam.org/item/CM_1986__60_2_237_0/)
- **Clozel 1990**, *The fundamental lemma for stable base change*, Duke Math. J. 61,
  255–302. Theorem 1.1 on p. 256, regular Levi descent in Lemma 2.12 and §6.3
  on pp. 267–268 and 291–292, §6 on pp. 282–297, and the scope boundary in §7
  on pp. 297–301. The entry for [24] is on p. 301.
  `clozel-1990-fundamental-lemma-stable-base-change`,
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
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73, 97–145. The local
  invariant condition in §2.1, pp. 102–105, and the quadratic comparison in
  §4, pp. 122–126, especially Lemma 4.6 on pp. 125–126.
  `clozel-1991-selfdual-galois`,
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
- **Artin–Tate 2009**, *Class Field Theory*, AMS Chelsea. The Grunwald–Wang
  special case and character prescription in Chapter X, Theorems 1 and 5,
  pp. 75 and 80. `artin-tate-2009-class-field-theory`,
  `af7ba934904a3c10012e6fd326cea493ffb6200d885d97583277bb45f935c3dd`.
  [Typeset edition](https://doi.org/10.1090/chel/366)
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
- **Keys 1987**, *L-indistinguishability and R-groups for quasisplit groups:
  unitary groups in even dimension*, Ann. Sci. École Norm. Sup. (4) 20, 31–64.
  The commuting algebra and normalized operators in §2, pp. 36–39.
  `Keys1987PrincipalSeries`,
  `fbf8f6aedb402994aab8bf5edb6ab143d2308cd40e4d81cca6c01773adfa63e1`.
  [Numdam](https://www.numdam.org/articles/10.24033/asens.1523/)
- **Silberger 1978 and 1979**, *The Knapp–Stein dimension theorem for p-adic
  groups*, Proc. Amer. Math. Soc. 68, 243–246, and the correction, 76, 169–170.
  The dimension formula appears in §2, p. 244, and in Keys 1987, Theorem 2.2, p. 37.
  The original article is `Silberger1978KnappSteinDimensionTheorem`,
  `83a373eaeac04aaed5e92896914bbe1b81376eca3a3b30e8db35e785c79ee84d`. The correction is `Silberger1979KnappSteinCorrection`,
  `c9a03e57e591d0c0783682cf2e91356994c9ec612815b6425a3f518c4476c187`.
  [Article](https://doi.org/10.1090/S0002-9939-1978-0492091-5),
  [correction](https://doi.org/10.1090/S0002-9939-1979-0534411-X)
- **Kato 1982**, *Irreducibility of principal series representations for Hecke
  algebras of affine type*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28, 929–943.
  The rational factors in §1.13, p. 933, and the criterion in Theorem 2.2, p. 935.
  `Kato1982Irreducibility`,
  `7a1cfa27e2f4f6f289ae0c9e639f56ce6f30d4b177590bc93bae64fd35b3cb28`.
  [University of Tokyo repository](https://doi.org/10.15083/00039616)
- **Borel 1976**, *Admissible representations of a semi-simple group over a
  local field with vectors fixed under an Iwahori subgroup*, Invent. Math.
  35, 233–259. The Jacquet comparison in Lemma 4.7, p. 248.
  `borel-1976-iwahori-fixed-vectors`,
  `3ad914b1d2dc0dd892d1e566cb4b34b5abb702035824a4315cbc5f13218eb1af`.
  [Journal article](https://doi.org/10.1007/BF01390139)
- **Li 1992**, *Some results on the unramified principal series of p-adic
  groups*, Math. Ann. 292, 747–761. The adjoint calculation in Lemmas 2.4–2.5
  and Corollary 2.6, pp. 752–754. `Li1992UnramifiedPrincipalSeries`,
  `2dcf757b7f9bfe86183fb2cf1d95eaebf05912a2596eadb25faf32f4ad4e40b0`.
  [Journal article](https://doi.org/10.1007/BF01444646)
- **Tits 1979**, *Reductive groups over local fields*, Proc. Sympos. Pure
  Math. 33, Part 1, 29–69. The relative local diagram in §§1.10–1.11,
  pp. 36–38, and the odd unitary example in §1.15, pp. 40–43.
  `tits-1979-reductive-groups-local-fields`,
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
- **Kaletha–Prasad 2023**, *Bruhat–Tits Theory: A New Approach*, New Mathematical
  Monographs 44, Cambridge University Press. The reflection generators of
  affine point stabilizers in Lemma 7.4.7, pp. 256–257.
  `kaletha-prasad-2023-bruhat-tits-new-approach`,
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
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
  parahoric Hecke algebras*, author's preprint arXiv:0808.3426v3. Constant
  term compatibility in §3.3.2, pp. 16–17, and descent in §§4.1–4.4,
  pp. 20–24. The auxiliary places and trace comparison are in §§8.1–8.4,
  pp. 44–48, including Remark 8.3.2 on the global constant on p. 46.
  `haines-2009-base-change-fl-central-parahoric`,
  `d5cb521318261b0bdc2a9026eb4333dff56e5aab33cc09d96c7e9f1eba6ff865`.
  [Author's preprint](https://arxiv.org/abs/0808.3426v3)
- **Kottwitz 1992**, *On the \(\lambda\)-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108, 653–665. The application of the fundamental
  lemma to (5.1) on pp. 661–663. `kottwitz-1992-lambda-adic-simple-shimura`,
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
