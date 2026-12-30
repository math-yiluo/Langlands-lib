# Kottwitz's Lefschetz side on the Harris CM tower at regular elements

> **Convention update.** Read the older unrestricted chart here as a conditional route. For Frobenius at `vθ` on the normalized tower the right-frame test uses `θ.comp (starRingEnd ℂ)`. The [proved route via purity](theorem-12-purity-route.md) uses regular support. The regular comparison also changes the CM index, so imposing regular support alone does not give the required statement. See [CM place and frame conventions](cm-frame-frobenius-conventions.md).

The endpoint is the regular-support case of
`CMHarrisKottwitzLefschetzGeometricSideStatement` in
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides`. On the
full Harris moduli tower the equality is
\(\iota(\operatorname{Lef}(h\circ\Phi_v^j))=|\ker^1(\mathbb Q,G)|\,\Gamma.\mathrm{value}\).
The scope is the division case with the endpoint's signature and coefficient
hypotheses. The count and the regrouping both use centralizer covolumes.
The passage to the displayed equality for the target test requires the
comparison of regular sums in §8.
See [JAMS], pp. 440–442, and [Inv], pp. 658–663.

## 1. The regular case

Write \(F/F^+\) for the CM extension (\(K/E\) in the prime-local modules),
\(A=\operatorname{End}_B(V)\) for the division algebra of degree \(n\) over
\(F\), and \(*\) for the adjoint involution on \(A\). The group \(G\) consists of
similitudes with rational multiplier. By regularity of \(\gamma_0\in G(\mathbb Q)\)
we mean separability of its reduced characteristic polynomial over \(F\).
At a place \(w\mid q_0\) of \(F\), use the same condition on the polynomial of
the component in \(A\otimes_F F_w\). Regular support at \(w\) means that the
finite Hecke test vanishes off this locus. Take \(p\ne q_0\). A nonzero
prime-to-\(p\) orbital integral then requires the \(w\)-component of the away entry
to have nonzero discriminant. Its polynomial is the scalar extension of the
rational entry's polynomial by the matching condition of a triple. For an
ordinary rational class in the geometric sum, conjugation in the finite adeles
preserves the same polynomial. Since \(F\hookrightarrow F_w\) is injective,
either nonzero contribution forces rational regularity. At good \(p\) the
finite test factors as \(h^p\otimes f_j\), so the support condition is tested
on the same away component in both calculations. See [JAMS], pp. 419–423,
and [Inv], pp. 660–663.

The algebra \(M=F[\gamma_0]\) is a field because it lies in a division algebra.
Over an algebraic closure the simple spectrum makes the matrix commutant equal
to the algebra of polynomials in the matrix. Descent gives
\([M:F]=n\) and \(Z_A(\gamma_0)=M\). The identity
\(\gamma_0^*=\nu(\gamma_0)\gamma_0^{-1}\) makes \(M\) stable under \(*\).
With \(M^+=\{x\in M:x^*=x\}\), the centralizer over \(\mathbb Q\)
is the torus \(T=\{x\in M^\times:xx^*\in\mathbb Q^\times\}\), interpreted on
algebras by scalar extension. In the elliptic case \(M^+\) is totally real
and \(M/M^+\) is CM. Indeed, a complex place of the fixed field gives a real
split direction in the norm-one torus, whereas at a real place the norm-one
factor is a circle. The regrouping in §3 also allows nonelliptic regular
stable classes, whose real stable sums vanish. See [JAMS], pp. 404–405,
419–423, and [Inv], pp. 658–659.

1. **Signs.** The real sign identities for regular elements are
   `KottwitzReal.compactFormSign_eq_one_of_isRegularSemisimple` in
   `Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction` and
   `KottwitzReal.centralizerSign_eq_one_of_isRegularSemisimple` in
   `Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction`.
   The finite sign is also \(1\), since a torus is quasi-split and inner
   twisting leaves its split rank unchanged. See [Signs], pp. 289–290,
   296–297, and [Inv], pp. 659, 662.
2. **Self-isogenies.** The rational group \(I\) of polarization-similitude
   self-isogenies of the virtual point and the rational centralizer \(I_0\)
   of \(\gamma_0\) identify with \(T\). The quasi-split form of a torus is
   the torus itself. A geometric conjugator induces an isomorphism of
   centralizers independent of the conjugator, because its ambiguity acts
   by inner automorphisms of a commutative group. The resulting isomorphism
   descends to the base field. This applies to the ordinary centralizer
   away from \(p\) and to the descent on the centralizer of the ordered norm
   at \(p\) given by twisted Frobenius. See [JAMS], pp. 422–423, 432–433.
3. **Cohomology of the centralizer.** The sequence of tori
   \[
   1\longrightarrow T\longrightarrow
      R_{M/\mathbb Q}\mathbb G_m\times\mathbb G_m
      \xrightarrow{(x,b)\mapsto xx^*/b}R_{M^+/\mathbb Q}\mathbb G_m
      \longrightarrow 1
   \]
   is exact after splitting, and Hilbert 90 for the two factors gives
   \[
   H^1(k,T)= (M^+\otimes_{\mathbb Q} k)^\times/
   \big(N_{M\otimes k/M^+\otimes k}((M\otimes_{\mathbb Q}k)^\times)\,k^\times\big)
   \]
   for any field \(k\supset\mathbb Q\). The cyclic Hasse norm theorem gives
   injectivity for the localization of the norm quotient before dividing
   by scalars, and quadratic reciprocity describes its image. The quotient
   by scalars is retained when computing the relative Hasse kernel of a
   similitude centralizer. See [JAMS], pp. 393–394, and [AT], pp. 19,
   51–52, 157–160.
4. **Endomorphisms of a point.** The endomorphism algebra relevant to \(I\)
   is the rational commutant of the PEL \(B\)-action and of the *virtual*
   Frobenius \(\pi_A\). The copy \(F[\pi_A]\) maps into it. On a
   prime-to-\(p\) rational Tate module the commutant of the same two
   actions has dimension \(n\) over the completed centre by the reduced
   simple spectrum. Faithfulness after rational \(\ell\)-adic scalar
   extension bounds the dimension of the rational commutant by this same
   number. Thus it is \(F[\pi_A]\cong M\), with the involution given by the
   polarization. The corresponding \(\gamma_0\) in [JAMS] is represented
   by \(\pi_A^{-1}\). At \(p\), inclusion into the isocrystal commutant
   followed by the same rank bound and descent identifies the
   self-isogeny torus. This uses the regular commutant calculation in
   place of the general \(p\)-adic Tate isomorphism and the description of
   noncommutative endomorphism algebras by Brauer invariants. See [Tate66],
   p. 134, and [JAMS], pp. 403–407, 419–423.

## 2. The count at regular elements, in covolume form

**C′.** Let the integral tower at a good \(p\) and its coefficient system be
given, with tame level \(K^p\). Write \(\theta_{\rm cnt}=\theta\circ
\mathrm{conj}\). Let \(D_{\rm cnt}\) be the `KottwitzLocal.TestDatum` in
`Langlands.Shimura.Unitary.KottwitzLocalTestDatum` at
\((\theta_{\rm cnt},j_{\rm Reflex})\) used by
`HarrisKottwitzPointCountStatement` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCount`. Write \(L_{\rm cnt}\)
for its unramified extension and \(\phi_{\rm cnt}=D_{\rm cnt}.\phi\) for
the characteristic function of its cocharacter double coset. The
Frobenius power and the comparison with the classical count conventions
are discussed in §8.

Let \(h^p\) be the regular-supported prime-to-\(p\) Hecke combination
and \(\xi\) the coefficient representation transported to \(\mathbb C\)
by \(\iota\). Write \(L_g\) for the sum of the traces on coefficient stalks
at the geometric fixed points of the Hecke correspondence and the
positive model Frobenius power at the count place. When the coefficient
morphism is given by an integral lattice map scaled to clear denominators,
use the fixed-point sum divided by that scalar, as in
`PointCountHeckeCoefficients.transportScalar` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCountCoefficients`. Use the same
Hecke weights \(w_g\) in \(h^p\) and in the fixed-point sum, combining repeated
double cosets when applying the support hypothesis. The required
finite-support identity is

\[
\iota\!\left(\sum_g w_g L_g\right)=
|\ker^1(\mathbb Q,G)|\!
\sum_{t=(\gamma_0;\gamma,\delta)}
\kappa(t)\operatorname{vol}\big(T_t(\mathbb Q)\backslash T_t(\mathbb A_f)\big)
\,O_\gamma(h^p)\,TO_\delta(\phi_{\rm cnt})\,\operatorname{tr}\xi(\gamma_0),
\qquad
\kappa(t)=\big|\ker[\ker^1(\mathbb Q,T_t)\to\ker^1(\mathbb Q,G)]\big|.
\]

Take the elliptic triple classes in the ordinary group with regular
rational entry, i.e. stable conjugacy of \(\gamma_0\), ordinary conjugacy
of \(\gamma\) away from \(p\) and twisted conjugacy of \(\delta\) for
arithmetic Frobenius on \(L_{\rm cnt}\). The ordinary away components and
the ordered norm of \(\delta\) are geometrically conjugate to the
corresponding components of \(\gamma_0\). The existing
`KottwitzTriple.EllipticClasses` in
`Langlands.Shimura.PEL.HarrisKottwitzTriples` has this indexing before the
regular restriction. The classical cocharacter double coset forces
condition (c) of [Inv] on nonzero terms. Its use for
\(TO_\delta(\phi_{\rm cnt})\) requires the comparison of count
conventions in §8. The occurrence step also uses the multiplier, integral
lattice and obstruction conditions in §7. See [JAMS], pp. 437–442,
and [Inv], pp. 661–662.

Give \(K^p\subset G(\mathbb A_f^p)\) and the extension hyperspecial
\(K_{r,{\rm cnt}}\subset G(L_{\rm cnt})\) volume one. Use the ordinary and
twisted Weil quotient measures for \(O_\gamma\) and \(TO_\delta\).
In ordinary coordinates \(g\) labels the weighted term
\(1_{K^p g K^p}\), with frame transporter \(\operatorname{op}(g^{-1})\),
by `awayHeckeCombinationTest_apply` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCountTerms`. The comparison
with the classical double coset is an input in §8. The centralizer Haar
measures defining these quotients give the Haar measures on
\(T_t(\mathbb A_f^p)\) and \(T_t(\mathbb Q_p)\) by the isomorphisms in
§1. Use their product and counting measure on the diagonal
\(T_t(\mathbb Q)\). Its finite-adelic covolume is finite in the elliptic
case, by discreteness of the diagonal there and compactness modulo the
split centre of the adelic torus quotient. Equivalently, choose the
measure on the reference torus and transport it to both centralizers.
The target matching in §3 likewise uses compatible ordinary and twisted
measures at \(p\). Comparing the count and target choices is part of §8.
The trace-density interface for the matching is
`KottwitzLocal.CentralizerTangentVolume` in
`Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer`. For split exact
norms the `KottwitzLocal.ReferenceCentralizerHaar.exists_associatedOrdinaryHaar`
and `KottwitzLocal.ReferenceCentralizerHaar.exists_associatedTwistedHaar`
proofs in `Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar` implement
the ordinary and twisted measure transports under their respective
conjugacy hypotheses. The hyperspecial \(K_p\subset G(\mathbb Q_p)\) for
the ordinary matching has volume one. The unit-level and quotient
conventions are those of [JAMS], pp. 432–433, and [Inv], pp. 662–663.

In (19.2), p. 441, one isogeny class gives the product with
\(\operatorname{vol}(I(\mathbb Q)\backslash I(\mathbb A_f))\).
Equations (19.3)–(19.4) multiply this by \(|\ker^1(\mathbb Q,I)|\) for a
triple that occurs. Lemma 17.2, pp. 435–436, gives that multiplicity and
Lemma 18.1, pp. 437–440, gives occurrence for every contributing triple.
Here \(I=I_0=T_t\). The factorization on p. 441 leading to (19.5), p. 442,
has the following torus argument. The map on Hasse kernels through
\(G\) identifies with the homomorphism
\(\ker^1(\mathbb Q,T_t)\to\ker^1(\mathbb Q,G/G_{\mathrm{der}})\),
since \(G_{\mathrm{der}}\) is simply connected and §7 identifies
\(\ker^1(\mathbb Q,G)\) with the cocentre Hasse kernel. The map is
surjective because \(Z(G)\subset T_t\) and the centre surjects on
\(\ker^1(\mathbb Q,G)\). In Case A of [JAMS], §7, pp. 393–394, the even
degree cocentre is a norm-one torus times \(\mathbb G_m\) with trivial
Hasse kernel. In odd degree the map from the centre gives a bijection on
Hasse kernels, using the odd power map on local quadratic norm quotients
and the vanishing of the degree-two obstruction for the finite derived
centre. All fibres of the torus map are therefore cosets of the relative
kernel. The product of its cardinality and \(|\ker^1(\mathbb Q,G)|\)
is \(|\ker^1(\mathbb Q,T_t)|\). The latter factor counts virtual
isogeny classes, and \(|\ker^1(\mathbb Q,G)|\) accounts for the full
moduli scheme in (19.5). The single-copy count is (19.6). See also
[JAMS], §8, p. 400.

C′ replaces the signed form with Tamagawa normalization in
`HarrisKottwitzPointCountStatement` in `Langlands.Shimura.PEL.HarrisKottwitzPointCount`,
which states [Inv], (5.1), pp. 661–662, with `HarrisTamagawaMeasure` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCountMeasures` and
`KottwitzGlobal.tamagawaNumber` in `Langlands.Shimura.PEL.HarrisKottwitzTamagawa`.
The regular summands use ordinary and twisted orbital measures and the
actual covolume of the same torus.

## 3. The geometric side at regular elements

For the target, let \(D_{\rm tar}\) be the local datum at \((\theta,j)\)
and \(\phi_{\rm tar}=D_{\rm tar}.\phi\). The spherical base change \(B\)
in `CMHarrisKottwitzLefschetzGeometricSideStatement` in
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides`
uses \(D_{\rm tar}\) and gives \(f_j=B.f_j\) on \(G(\mathbb Q_p)\).
Use \(\varphi=h^p\otimes f_j\) at the good primes of §8.

**D′.** `KottwitzGlobal.GeometricSide.value` in
`Langlands.Shimura.PEL.HarrisKottwitzGeometricSide` is the rational class
sum \(\sum_\gamma \operatorname{vol}(\Gamma_\gamma\backslash C_\gamma)
O_\gamma(f_\infty\otimes\varphi)\). Here \(C_\gamma\) is the centralizer in
\(G_1\times G(\mathbb A_f)\), the quotient by \(A_G(\mathbb R)^0\), and
\(\Gamma_\gamma\) is the image of the rational centralizer in it. The
ambient product Haar measure is \(\mu_1\) on \(G_1\) times the finite Haar
measure giving the ordinary level \(K_U\) volume one. With regular support
the regrouped value is

\[
\Gamma.\mathrm{value}=\sum_{(s,c)}
\kappa(s)\operatorname{vol}(\Gamma_\gamma\backslash C_\gamma)
\,O_c(f_\infty\otimes\varphi),
\]

where \(s\) is a regular rational stable class, \(c\) an ordinary adelic
class in \(s\), and \(\gamma\in G(\mathbb Q)\) represents \(c\).
Transport one real centralizer measure and one finite product measure
from \(T_s\) to the centralizer of each representative. Use counting
measure on \(\Gamma_\gamma\). The rational, adelic and local
centralizer isomorphisms commute with the diagonal, so the covolumes
agree for the rational representatives of \(c\), and the transported
measures also make this factor constant as \(c\) varies within \(s\).
Stable conjugation preserves the trace pairing in the real Lie
algebra, so the real transports use the common density scale in the
stable orbital formula.
For real elliptic \(s\), \(T_s(\mathbb R)/A_G(\mathbb R)^0\) is compact.
Project the rational diagonal to the finite torus. Integration over the
compact real factor over each fibre of the quotient gives
\[
\operatorname{vol}(\Gamma_\gamma\backslash C_\gamma)
=m_\infty(s)\operatorname{vol}\big(T_s(\mathbb Q)\backslash T_s(\mathbb A_f)\big),
\qquad
m_\infty(s)=\operatorname{vol}\big(T_s(\mathbb R)/A_G(\mathbb R)^0\big).
\]
The proved `KottwitzReal.harrisRegularEllipticCentralizerVolume` in
`Langlands.Shimura.PEL.HarrisRegularEllipticCentralizerVolume` compares this
real mass to the compact-form mass at the common trace-density scale.
For the finite comparison there is a general
`KottwitzGlobal.rationalCentralizerCovolume_eq_of_finiteConj` in
`Langlands.Shimura.PEL.HarrisKottwitzCentralizerCovolume`, conditional on
`UnitarySimilitudeInnerTwistCovolumeStatement` in
`Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement` and
`SimilitudeCongruenceVolumeOrderIndependenceStatement` in
`Langlands.Global.SimilitudeCongruenceVolumeOrderIndependenceStatement`.
The regular comparison uses transport along rational torus isomorphisms.
See [Inv], pp. 659–660, and [JAMS], pp. 432–433, 441–442.

**N.** Every adelic class \(c\) in \(s\) has a rational representative.
The obstruction group \(\mathfrak K(T/\mathbb Q)\) vanishes by [Inv], §2,
Lemma 2, p. 658. The regular form of the arithmetic argument uses the norm
quotients of §1 as follows.

- Relative local conjugacy classes are the neutral fibres of
  \(H^1(\mathbb Q_v,T)\to H^1(\mathbb Q_v,G)\). Using the multiplier
  sequences of \(T\) and \(G\), lift each such class to the norm-one torus
  \(T^1\). A scalar boundary adjustment makes the image of the lift
  neutral in \(H^1(\mathbb Q_v,G^1)\), where \(G^1\) is the multiplier-one
  group. The lift can be chosen trivial at almost all places.
- The reduced norm on \(G^1\) restricts to \(N_{M/F}\) on \(T^1\).
  Thus its map on local norm quotients is \(N_{M^+/F^+}\). The product
  of the quadratic local norm characters of the lift above each place
  of \(F^+\) is \(1\) by reciprocity and functoriality of the norm.
  Quadratic idelic reciprocity then gives a principal representative
  in \(M^{+\times}\) of the local norm data. The Hasse norm theorem
  is the kernel assertion, and the product condition gives the image
  assertion.
- The global class so obtained maps into \(\ker^1(\mathbb Q,G)\).
  Subtract a class from \(\ker^1(\mathbb Q,Z(G))\) as in §2. The
  homomorphism to the cocentre shows that the adjusted class is
  globally neutral in \(G\), while it has the prescribed localizations.
  Trivializing it in \(G\) produces a rational conjugacy class. At almost
  all finite places the regular integral transporter has a smooth
  connected torus as stabilizer, so the local conjugators can be taken
  integral there by finite-field Lang and smooth lifting. This supplies
  adelic conjugacy. See [Lang], pp. 557–558.

The norm inputs include the proved `Langlands.Global.cyclicNumberFieldHasseNorm`
in `Langlands.Global.Arithmetic.CyclicHasseNorm` and
`Langlands.ClassFieldTheory.Global.quadraticIdeleNormObstruction_eq_one_iff`
in `Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction`.
The Library also proves the locally liftable scalar-class vanishing
in the field-coordinate model of the dual torus as
`KottwitzGlobal.mem_range_dualTorusScalar_of_isLocallyLiftableFieldAction`
in `Langlands.Shimura.PEL.HarrisKottwitzTorusFieldAction`.
For every occupied \(c\), the general equivalence
`Langlands.GroupScheme.adelicallyConjugateClassesEquivRelativeHasseKernel`
in `Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses` identifies
the rational classes in it with
\(\ker[\ker^1(\mathbb Q,T_s)\to\ker^1(\mathbb Q,G)]\).
In particular there are \(\kappa(s)\) of them. Related unitary
constructions are `exists_rational_unitaryConjugate_of_regularNorm`
and `hasRationalUnitaryRepresentatives_of_regularNorm` in
`Langlands.Shimura.Unitary.HarrisClozelRegularGramObstruction`, and
`exists_sum_fibre_twistedOrbitalTerm_eq_half` in
`Langlands.Shimura.Unitary.HarrisClozelFibreGeometricSum`. They treat a
regular twisted norm with its unitary hypotheses and illustrate the
Gram obstruction and the resulting regrouping. See [AT], pp. 19,
51–52, 157–160, [JAMS], pp. 393–394, and [Inv], pp. 658, 660.

**S and comparison.** The real stable orbital sum
`KottwitzReal.stableOrbitalIntegral` in
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`, the local matching clause
`KottwitzLocal.StableOrbitalMatchingAt` in
`Langlands.Shimura.Unitary.KottwitzSplitChartMatchingReduction`, and
`TripleOrbitalData.sign` in `Langlands.Shimura.PEL.HarrisKottwitzPointCountTerms`
all have sign \(1\) on regular classes by §1. Group the D′ terms by a
fixed \(s\) and a fixed away class \(\gamma\). By N the remaining real and
\(p\)-adic ordinary classes run independently over their stable classes.
Factor the orbital integral with the product measures. The real sum
vanishes for nonelliptic \(s\) by `KottwitzReal.HasStableOrbitalValues`
in `Langlands.Shimura.PEL.HarrisKottwitzRealTests`. In the elliptic case
the same hypothesis gives \(\operatorname{tr}\xi(\gamma_0)/m_\infty(s)\),
which cancels the real mass. The matching for \(B\) replaces the ordinary
\(p\)-sum for \(f_j\) by the twisted sum \(P_{\rm tar}(s)\) for
\(\phi_{\rm tar}\) at \(\gamma_{0,p}\), as defined in §8. A class
without a \(D_{\rm tar}\)-norm has zero ordinary stable sum. Thus the
target geometric term for the pair \((s,\gamma)\) is
\[
\kappa(s)\operatorname{vol}(T_s(\mathbb Q)\backslash T_s(\mathbb A_f))
\,O_\gamma(h^p)\,\operatorname{tr}\xi(\gamma_0)\,P_{\rm tar}(s).
\]
The count divided by \(|\ker^1(\mathbb Q,G)|\) groups into terms of
this form with \(P_{\rm cnt}(s)\) and the count's away test, coefficient
character and measures. The endpoint uses the identity of the two regular
sums after transport in §8. A term-by-term comparison at a fixed
\((s,\gamma)\) requires the transport to preserve that pair and its weight.
The rational-class regrouping replaces the use of
`HarrisKottwitzLemma41Statement` in
`Langlands.Shimura.PEL.HarrisKottwitzLemma41` by a rational-class
regrouping with ordinary Haar measures. See [Inv], Lemma 3.1, p. 659,
and the matching in §5, pp. 662–663.

For the trace on the left of the target, take the smooth proper models
at the target place \(v_\theta\mid p\) with the generic level
identification of §4. A
`CMHarrisCoefficientModel` in
`Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel` supplies the
finite locally constant torsion stages with annihilators invertible
at \(v\) and a compatible identification with the Harris coefficients
on the generic fibre. The implemented `cmHarrisLambdaSpecializationIso`
in `Langlands.Shimura.PEL.HarrisKottwitzAdicSpecialization` identifies
the generic \(\lambda\)-adic cohomology with the scalar extension of
the geometric special-fibre inverse limit. In the same module the
proved `cmHarrisLambdaSpecializationIso_geometricFrobenius` carries
the action of the generic geometric Frobenius lift at \(v_\theta\) to
pullback by model Frobenius on the geometric special fibre.

Use a normal refinement with finite deck group, a finite étale lift
of its inclusion with deck action, and a lift of the scaled Hecke
transporter. The lifts must agree with the respective generic level
arrows, and the two legs and coefficient maps restrict to the closed
fibre. The proved `cmHarrisNormalLefschetz_trace` in
`Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzTrace` matches the
special-fibre trace in each degree with the generic trace of geometric
Frobenius, normalized transporter pullback and normal trace, multiplied
by \(m^e m^{t-s}\) for the rational coefficient prime \(m\), inclusion
exponent \(e\), and transporter source and target scales \(s,t\).
The proved `cmHarrisNormalLefschetzFormula` in
`Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzFormula` takes the
formula of §5 as an input, with a proper étale transporter lift and
\(j>0\). It uses \(\ell\ne p\) and a coefficient uniformizer whose
positive power is associated to \(m\) in \(\mathcal O_\lambda\).
Under the division and signature hypotheses it identifies the
alternating scaled trace in the Harris cohomological range with the
corresponding fixed-point stalk sum. Divide by the coefficient scaling
factors, pass to the chosen tame Hecke levels and compare the lifted
correspondences over the two traits as in §8. This gives the stalk sum
to which §2 applies. The regular sum comparison
`CMHarrisKottwitzRegularCountTestComparisonStatement` in
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison`
is then the input that yields
\(|\ker^1(\mathbb Q,G)|\,\Gamma.\mathrm{value}\). See [JAMS],
pp. 375–376, 392–393, and [Inv], pp. 661–662.

## 4. The integral model

**A1.** At each \(p\) with a prime-local datum, and for every sufficiently
small tame level \(U\), represent the integral level functor by a scheme
separated and of finite type over \(\mathcal O_F\otimes \mathbb Z_{(p)}\)
in the prime-local reflex convention. Use
`HarrisKottwitzPrimeLocalDatum` in
`Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatum`,
`WithAwayLevel.classTowerPresheaf` in
`Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf` and
`IntegralRepresentation` in
`Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability`.
Work relative to the fine polarized moduli schemes, fixing a bounded
polarization degree by a level lattice and a representative of the
prime-to-\(p\) isogeny class. The endomorphism graphs sit in a disjoint
union of projective Hilbert schemes. For a finite list of order
generators the adjoints are prescribed by the Rosati condition. For
a generator \(b\), restrict the product polarization to its graph.
The degree is bounded by the degree of the underlying polarization
and by a bound for the trace of \(b^*b\) on the fixed-dimensional Tate
module. Indeed, the graph polarization is given by \(1+b^\dagger b\)
relative to the polarization on the source, with nonnegative
eigenvalues for \(b^\dagger b\) by Rosati positivity. The representation
of the rational order algebra in that dimension has only finitely
many characters. This bounds the Hilbert polynomials of the graphs.
Impose the order relations, Rosati compatibility, and the Lie determinant
as closed equations and impose the level on the corresponding finite
étale covers. Descent uses a sufficiently small level to remove
automorphisms. The Library proves
`Langlands.AbelianScheme.PolarizedFiniteLevel.largeLevelRepresentability`
in `Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityProof`
for ordinary polarized full-level moduli. The boundedness and
relative representability for these PEL tuples are the additional
inputs. `IntegralRepresentabilityStatement` in
`Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability` asks in
addition for smoothness at the given \(p\). The finite-type proof
programme uses the bounded relative presentation. Kottwitz invokes
smoothness for his finite-type argument on p. 392. See [JAMS], §5,
pp. 389–392, and [Lan], Ch. 2, pp. 109–110, for the relative
finite-type method.

**A2.** For the two sufficiently small tame levels and a level inclusion,
the fibre of choices refining an existing prime-to-\(p\) level orbit is
the finite coset set of the smaller level in the larger. It is finite
locally constant on the base, and is a torsor under the finite quotient
for a normal inclusion. Translation is an isomorphism.
`IntegralLevelMapFiniteEtaleStatement` in
`Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability` states
finiteness and étaleness of the induced maps of representing schemes.
For a forgetful inclusion, a representative of any geometric level
orbit for the larger group defines an orbit for the smaller group.
Thus each geometric fibre has a lift, which gives surjectivity. See
[JAMS], §6, p. 392.

**A3.** Fix the global small level \(K_U\) and the rational datum. Use
fixed integral order and lattice data, a polarization-degree bound and
a fixed finite tame presentation to build one representing model at
that level over \(\mathcal O_F[1/N]\). Include the local comparisons of
its functor after localization with the A1 functors at every good \(p\),
with hyperspecial level equal to the \(p\)-component of \(K_U\).
In particular, for a chart with the target's splitting
\(K_U=K_p K^p\), the associated prime-local datum must identify its
order, lattice and determinant conditions with those of this model.
Equality of the hyperspecial subgroups is the level condition. The
identification of the integral moduli functors is a separate input.
An abstract model spread from the generic fibre, or a family of
unrelated prime-local representing schemes, gives no such identification
uniformly over \(p\).

By A4 the generic fibre of the model is the rational level with the
reflex convention transported as below. The generic geometry input is
smoothness of the rational level and properness in the division case.
The conditional `divisionCMRepresentabilityStatement_of_criteria` in
`Langlands.Shimura.PEL.HarrisTaylorCMDivisionCriteria` gives the generic
division representability from the generic quasi-projective, lifting and
valuative criteria. For a model of finite presentation, EGA IV 17.7.8(ii) spreads
smoothness and IV 8.10.5(xii) spreads properness after enlarging \(N\).
Then A2 gives both properties for every smaller tame level at each
fixed good \(p\). For any other sufficiently small tame level with the
same \(K_p\) and datum, pass through its intersection with \(K^p\) and
use the finite étale forgetful map to the other level. Geometric level
lifting in A2 makes this map surjective. Smoothness is étale local on
the source, and universal closedness descends along the surjection
after each base change. A1 supplies finite type and separatedness for
properness. The finite exceptional set for the base thus depends on
the chosen global datum and level. The target needs that uniformity
for the base and the finite family of Hecke levels, with the supports
of the chosen adelic representatives included in the exceptional set
where necessary to make them tame, as well as \(q_0\). The exceptional set is chosen
before the good \(p\), chart and tame refinements, Frobenius power and
coefficient place. The smoothness argument is finite-presentation
spreading from the generic level. See [JAMS], pp. 389–393, 398–400,
[Inv], pp. 655–656, 661, [EGA3], pp. 37–38, and [EGA4], p. 75.

**A4.** `GenericFibreComparisonStatement` in
`Langlands.Shimura.PEL.HarrisKottwitzGenericFibre` is proved by
`genericFibreComparison` in `Langlands.Shimura.PEL.HarrisKottwitzGenericFibreProof`.
The comparison restricts the componentwise integral presheaf to
characteristic zero at the supplied hyperspecial lattice stabilizer.
It identifies it with the rational product-level presheaf transported
along CM conjugation. Naturality includes every tame level arrow and
generic base map. With the representing schemes this gives the generic
fibre identifications for the tower and the Hecke legs. See [JAMS],
pp. 389–393, 398–400.

## 5. The Lefschetz formula

The goal of B1–B5 is `FrobeniusCorrespondenceLefschetzStatement` in
`Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz`. The base
\(X_0/\mathbb F_q\) is smooth and proper, the first model leg is finite
étale with a supplied finite geometric torsor \(P\) on the geometric
fibre, and the second model leg is proper. Write \(X\) for the
geometric fibre, \(C=P.V.\mathrm{left}\), \(c_1'=P.V.\mathrm{hom}\) and
\(c_2'\) for the two geometric legs. Let \(L=(L_r)\) be the lisse
reduction system and \(F^j\) the geometric-fibre morphism induced by the
\(j\)-th power of the model \(q\)-Frobenius, \(j>0\). The package
references in this section are in namespace
`AlgebraicGeometry.ProEtale.CondensedRing` of [Weil].

**B1.** Compare the Library's \(K_\lambda\otimes_{\mathcal O_\lambda}
\varprojlim_r H^i(X,L_r)\) with the cohomology of the corresponding
pro-étale bounded constructible \(\overline{\mathbb Q}_\ell\)-object
after coefficient extension. The comparison used here must transport
pullback with coefficients, trace along the finite étale Galois cover
and the model Frobenius action. It also provides the corresponding
identification at geometric stalks. The inverse-limit convention is
[SGA], Rapport 2.9–2.11, pp. 84–85.

**B2.** Use the package `Correspondence` in
`WeilConjectures.TraceFormula.Correspondence`. Its first leg is
exceptional and its second leg is ordinary. Use
\((c_1',F^j\circ c_2')\) with the composed coefficient morphism
from the ordinary pullback to the exceptional pullback. To form it,
pull the Frobenius structure back by \(c_2'\), follow it by the Hecke
coefficient map, and identify the first leg's ordinary and
exceptional pullbacks by étaleness. The adjunction formula for the
package global operator is pullback, coefficient map and trace, so
B1 compares it with the Library operator on the inverse limit.
The equalizer represents the geometric points \(y\) with
\(c_1'(y)=F^j(c_2'(y))\). See [Var], 1.1.9 and 1.2.2, pp. 8–10,
with the legs interchanged.

**B3.** At a fixed geometric point \(y\) over \(x\), the étale leg
makes the pullback of \(\mathfrak m_x\) generate \(\mathfrak m_y\).
The twisted leg pulls \(\mathfrak m_x\) into
\(\mathfrak m_y^{q^j}\). On the geometric fibre this is the relative
Frobenius ideal calculation with the base-field conjugation accounted
for. Delete from the support the other points of the finite étale
fibre over \(x\). In the resulting open neighbourhood the fibre is the
single reduced point \(y\) and the ideal inclusion, with exponent
\(1\) in the definition, proves `Correspondence.IsContractingAt` in
`WeilConjectures.TraceFormula.LocalTermLocality`. The fixed scheme is
finite reduced: the two differential maps are an isomorphism and
zero, respectively, so the fixed tangent space is zero at each
geometric closed point, and the equalizer is proper and of finite
type. The package's
`Correspondence.isContractingAt_ofGraph_frobeniusIterate` in the same
module supplies the graph calculation. The required extension uses
the support restriction and the étale fibre calculation above.
See [Var], 1.1.9, p. 8, 2.1.1, p. 17, and 2.2.3–2.2.4, p. 19,
and [SGA], Rapport 3.6, p. 88.

**B4.** Compare the trace class at the fixed point with that of the
open support of B3. The supported restriction description in
`WeilConjectures.TraceFormula.SupportedRestriction` reduces this
comparison to the pullback of the coefficient mate, exchange map
and evaluation to the fixed point. On the restricted support use
`Correspondence.restrict_traceClass_eq_pushforward_of_isContractingAt`
in `WeilConjectures.TraceFormula.ContractingLocalTerm`. The resulting
trace class is the pushforward of the class of the endomorphism
of the stalk. Its integral is the categorical trace by
`Correspondence.integral_traceClass_ofEnd` in
`WeilConjectures.TraceFormula.PointNormalization`. For the lisse
coefficient object in degree zero this is the ordinary trace,
with B1 and B2 identifying its endomorphism with the composite
Frobenius and Hecke stalk map. Each geometric fixed point contributes
that trace once. See [Var], Theorem 2.1.3, pp. 17–18, and [SGA],
Rapport 3.6 and 3.8, p. 88.

**B5.** Apply `Correspondence.trace_globalOperator_eq_sum_localTerm`
in `WeilConjectures.TraceFormula.LefschetzVerdier` to the original
proper correspondence and its finite disjoint fixed locus. Properness
identifies compactly supported and ordinary cohomology. The
categorical trace of the bounded complex is the alternating trace
on cohomology. B1 identifies the finite-dimensional spaces, the vanishing
outside a finite degree range and their operators after scalar
extension. Descend the resulting scalar identity along
\(K_\lambda\hookrightarrow\overline{\mathbb Q}_\ell\). This gives
the equality and finiteness clauses of the Library statement for every
positive \(j\). See [Var], 1.2.2–1.2.6, pp. 9–11, and Theorem
2.3.2, pp. 20–21, and [JAMS], pp. 375–376.

## 6. The proof of the count at regular elements

1. **Virtual objects and realizations.** In [JAMS], §10,
   pp. 402–405, an object over \(k_r\) is \((A,u)\) with \(A\) over
   \(\bar k\) and \(u:\sigma^r A\to A\) a prime-to-\(p\) isogeny.
   The virtual Frobenius is \(u\) composed with the relative
   \(p^r\)-Frobenius. A \(c\)-polarization means
   \(\pi_A^*\lambda=c\lambda\) for \(c=p^r c_0\) with \(c_0\) a
   \(p\)-unit. Use morphisms commuting with \(\pi_A\), the Rosati
   \(B\)-action, and the induced Tate modules and polarized isocrystal.
   This virtual category with the \(c\)-polarization is to be stated.
2. **Tate away from \(p\).** [JAMS], Lemma 10.7, p. 406, identifies
   the rational Hom spaces of virtual objects after \(\ell\)-adic
   scalar extension with Frobenius-equivariant Hom spaces. The
   ordinary finite-field input
   `Langlands.AbelianVariety.TateTheoremStatement` in
   `Langlands.AbelianVariety.FiniteField.TateTheoremStatement` is stated.
   To apply it, descend the underlying variety and all its geometric
   endomorphisms to a finite field \(k_{rs}\), and write \(\pi_0\)
   for that model's genuine Frobenius. The \(c\)-polarization gives
   semisimplicity of the virtual Frobenius \(\pi_A\) by Lemma 10.2,
   pp. 404–405. Lemma 10.6 then gives \(\pi_0^t\in\mathbb Q[\pi_A]\)
   for some \(t>0\). Two embeddings of \(\mathbb Q[\pi_A,\pi_0]\)
   agreeing on \(\pi_A\) give values of \(\pi_0\) of equal absolute
   value everywhere. The Weil-number property gives this away from
   \(p\) and at infinity, and the prime-to-\(p\) comparison of
   \(\pi_A^s\) with \(\pi_0\) gives it above \(p\). The ratios are
   roots of unity, so one exponent works for all pairs. Thus a map
   commuting with virtual Frobenius commutes with the genuine
   Frobenius of the degree-\(t\) base extension. Its powers are dense
   in the Galois group of that finite field, so the Tate-module map
   is Galois equivariant. Apply ordinary Tate comparison there, extend
   scalars to \(\mathbb Q_\ell\) and take the virtual commutant.
   For Hom use the product of the two objects
   and its off-diagonal Hom summand, so the power comparison applies
   to both at once. The Frobenius power comparison and virtual Hom
   comparison are to be stated. The dimension argument of §1 gives
   the endomorphism algebra at a regular point, and Tate's Hom
   comparison supplies the isomorphism and descent arguments between
   points. See [JAMS], Lemmas 10.6–10.7, pp. 405–406, and [Tate66],
   pp. 134–136.
3. **Dieudonné modules and the determinant.** Use
   `Langlands.PDivisibleDieudonneStatement` in
   `Langlands.Geometry.FormalGroup.DieudonneStatement` (stated) for
   the integral anti-equivalence and its compatibility with
   duality and base change. Write \(M_{\rm D}=M_{\rm D}(A[p^\infty])\)
   over a perfect field \(k\) of characteristic \(p\), and let
   \(\sigma\) be Frobenius on \(k\) and its Witt vectors. In the
   contravariant convention Verschiebung \(V\) induces a
   \(\sigma^{-1}\)-semilinear isomorphism
   \(M_{\rm D}/F M_{\rm D}\simeq V M_{\rm D}/pM_{\rm D}\)
   because \(V\) is injective and \(VF=p\). The target identifies
   linearly with \(\omega_A\), the cotangent space at the origin.
   Equivalently
   \(M_{\rm D}/F M_{\rm D}\simeq\omega_A^{(p)}\) linearly over \(k\),
   where the superscript denotes scalar pullback along \(\sigma\).
   The comparison carries the endomorphism action, with the action
   also pulled back on \(\omega_A^{(p)}\). See [Tian], §3.1,
   (3.1.1)–(3.1.3), pp. 408–409.

   In Kottwitz's dual lattice convention, \(\Phi\) is
   \(\sigma\)-semilinear and \(\Phi\Lambda/\Lambda\) identifies with
   \(\sigma(\operatorname{Lie} A)\) over the field of \(A\).
   The determinant condition is tested on
   \(\sigma^{-1}(\Phi\Lambda/\Lambda)\), pulling the action back
   along inverse coefficient Frobenius. At regular elements the isocrystal
   commutant is computed from its ordered norm and torus descent as
   in §1, replacing the general comparison of Lemma 10.8. The
   tangent comparison is a separate input to be stated. See [WH],
   pp. 524–525, and [JAMS], pp. 403–404, 407, 430–432.
4. **The triple of a point.** In the classical frame group, obtain
   \(\gamma_{\rm fr}\) from \(\pi_A^{-1}\) on the compatible prime-to-\(p\)
   Tate frames and \(\delta_{\rm fr}\) from \(\Phi\) on the rational
   \(p\)-isocrystal frame.
   The regular form of Lemma 14.1 embeds the commutant field
   \(F[\pi_A]\), with its Rosati involution, in
   \(\operatorname{End}_B(V)\) with its adjoint. This realizes
   \(\gamma_{0,{\rm fr}}\) as the image of \(\pi_A^{-1}\) up to stable
   conjugacy, with the prescribed multiplier and \(p\)-norm.
   The rational embedding must respect involutions. At regular
   elements its centralizer is the field torus itself. The comparison
   of classical and ordinary conventions in §8 must identify these
   entries with those of `KottwitzTriple` in
   `Langlands.Shimura.PEL.HarrisKottwitzTriples`. The construction
   from a point is to be stated. The obstruction clause uses the
   regular vanishing from §3 and the cocharacter support at \(p\).
   See [JAMS], pp. 418–424, 428–429, and [Inv], pp. 658, 662.
5. **One isogeny class.** Using A1–A2 and the Dieudonné tangent input,
   describe a point with a chosen rational isogeny to the fixed
   virtual object by its away-level frame and a self-dual-up-to-scalar
   \(B\)-stable lattice. The determinant on
   \(\sigma^{-1}(\Phi\Lambda/\Lambda)\) translates into the
   cocharacter double coset describing the relative position of
   \(\Lambda\) and \(\Phi\Lambda\). In the lattice coordinates of
   [JAMS], pp. 430–432, this is \(K_r\sigma(a)K_r\) for the
   canonical cocharacter representative \(a=\mu(p^{-1})\).
   Divide by \(I(\mathbb Q)=T(\mathbb Q)\) to count the fixed points.
   Weil quotient integration gives the covolume times the classical
   ordinary and twisted orbital integrals. The frame relation on the
   stalk gives the character at \(\gamma_{0,{\rm fr}}\). The comparison
   of count conventions in §8 must identify these orbital integrals and
   the character with \(O_\gamma(h^p)TO_\delta(\phi_{\rm cnt})\) and
   \(\operatorname{tr}\xi(\gamma_0)\) in ordinary coordinates.
   The regular form of (19.2) is to be stated.
   See [JAMS], §16, pp. 429–434, and p. 441.
6. **Multiplicity of a triple.** In the regular forms of Lemmas
   17.1 and 17.2 the polarization changes are controlled by
   \(H^1(\mathbb Q,T)\), with positivity expressed by neutrality at
   the real place. Two isogeny classes give the same triple exactly
   when their difference in this classification is locally
   trivial. The Tate and isocrystal comparisons identify the
   local data and the norm quotients of §1 control the cocycles.
   Thus an occupied fibre has cardinality \(|\ker^1(\mathbb Q,T)|\).
   The regular virtual-isogeny fibre result is to be stated.
   See [JAMS], pp. 434–436.
7. **Occurrence and assembly.** Use §7 for every admissible regular
   triple. Sum the single-isogeny-class identity over the occupied
   fibres, discard terms with zero orbital weight and apply the
   factorization of §2. This is C′, to be stated. See [JAMS],
   Lemma 18.1, pp. 437–440, and §19, pp. 440–442.

## 7. The existence step

Use the classical frame labels \((\gamma_0;\gamma,\delta)\) in this
section, with the comparison to the ordinary count triple as in §8.
For an elliptic regular \(\gamma_0\) and locally matching
\((\gamma,\delta)\), produce a \(c\)-polarized virtual \(B\)-abelian
variety over \(k_r\) of the PEL dimension with Frobenius corresponding
to \(\pi=\gamma_0^{-1}\), and realize the prescribed away and twisted
classes. The conditions of [JAMS], Lemma 18.1, pp. 437–438, are
\(\pi\pi^*=c=p^r c_0\) with \(c_0\) a \(p\)-unit, trivial triple
invariant, and a lattice with \(\Lambda\subseteq(\delta\sigma)\Lambda\).
The comparison of count conventions in §8 must carry the nonzero
\(p\)-orbital integral to the classical cocharacter relative position
and the central-character condition. The Frobenius eigenvalues have
complex absolute value \(c^{1/2}\) and are integral at \(p\). The multiplier can contain
the prime-to-\(p\) isogeny factor \(c_0\), so the virtual statement
is the required finite-field form. An ordinary Weil \(p^r\)-number
arises in the genuine finite-field case. Both routes require the
local realization step below after constructing an object with the
given Frobenius. See [JAMS], pp. 438–440.

**Local realization for E1 and E2.** Let \(X\) be a reference
\(c\)-polarized virtual \(B\)-abelian variety with the required
Frobenius characteristic polynomial. Identify its commutant field
with \(M\), including the involution. Use the Tate and isocrystal
inputs of §6 to compare the underlying \(B\)-modules with Frobenius
action. The differences between the resulting polarized Tate
modules away from \(p\) and polarized isocrystals at \(p\) for \(X\)
and \((\gamma,\delta)\) define a finitely supported family
\(\beta_v\in H^1(\mathbb Q_v,T)\).
The real difference is neutral because the two real local invariants
come from the same rational element and Hodge datum.

The auxiliary character \(\alpha(\gamma_0;X)\) of the fixed dual
torus \(\widehat T^\Gamma\) is the product of the local characters
assigned to \(X\) by [JAMS], §15. Here \(\Gamma\) is the absolute
Galois group of \(\mathbb Q\). Lemma 15.2, pp. 423–429, gives its
vanishing. The proof reduces by Morita equivalence to the rank-one
CM calculation of Lemma 13.2, pp. 417–418, which uses the polarized
comparison for the CM lift in Lemma 13.1, pp. 415–416. Pull the
prescribed triple invariant back to \(\widehat T^\Gamma\).
Its quotient by \(\alpha(\gamma_0;X)\) is
\(\prod_v \langle\beta_v,-\rangle|_{\widehat T^\Gamma}\), using the
local Tate–Nakayama characters of \(H^1(\mathbb Q_v,T)\). Both
invariants are trivial, so the product is trivial. By the
localization criterion used in [JAMS], pp. 439–440, this is the
condition for \((\beta_v)_v\) to be the localization of a class
in \(H^1(\mathbb Q,T)\). Its real localization is neutral, so
Lemma 17.1 gives a polarized object with the prescribed differences
as in §6. These differences match its local realizations to the
given triple.

In the norm quotients of §1, write \(b_v\in
(M^+\otimes_{\mathbb Q}\mathbb Q_v)^\times\) for representatives
of \(\beta_v\) and choose \(b_v=1\) off a finite set. The localization
condition amounts to finding scalars \(a_v\in\mathbb Q_v^\times\),
almost all \(1\), such that
\[
\prod_v\prod_{w\mid v}\epsilon_w\big((a_v b_v)_w\big)=1,
\]
where \(w\) runs through places of \(M^+\) and \(\epsilon_w\) is the
local quadratic norm character for \(M/M^+\). The adjusted idèle
then has a principal representative modulo norms by the proved
`Langlands.ClassFieldTheory.Global.quadraticIdeleNormObstruction_eq_one_iff`
in `Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction`.
The auxiliary vanishing and the comparison and localization of the
polarization differences are to be stated for the regular PEL
realizations. See [AT], pp. 51–52, 157–160, and [JAMS],
pp. 423–429, 434–435, 439–440.

**E1. Honda–Tate existence.** Use the existence step for Weil numbers
from [Honda], pp. 83–84, 88–91, and [Tate352], Théorème 1, p. 96,
and §§4–5, pp. 102–107. Construct a complex torus of CM type with a
Riemann form, algebraize it, descend the abelian variety with its CM
action to a number field and acquire good reduction at the chosen
place after a finite extension. The Shimura–Taniyama formula computes
the Frobenius valuations from the CM type. The virtual argument of
[JAMS], Lemmas 10.12–10.13, pp. 408–410, passes to a power of a
\(c\)-number that can be adjusted by a \(p\)-unit to a Weil number,
then uses the resulting prime-to-\(p\) isogeny and restriction of
scalars to recover the virtual Frobenius. At regular elements the
PEL multiplicity is one after Morita reduction. The construction
needs the \(B\)-module of that size, with \(M=F[\pi]\) acting
as a maximal field of its commutant, and the compatible
polarization. One uses the splitting of \(B\otimes_F M\), the local
isocrystal ranks and Rosati positivity as in [JAMS], pp. 402,
437–440. In the CM construction a realization of rank one over \(M\)
and matrix multiplicity given by the split \(B\otimes_F M\)-module
provide the dimension to be checked. The necessary existence fragment
is narrower than the general endomorphism-algebra classification.

`Langlands.AbelianVariety.HondaTateClassificationStatement` and
`Langlands.AbelianVariety.HondaTateEndomorphismAlgebraStatement` in
`Langlands.AbelianVariety.FiniteField.HondaTateStatement` are stated.
They concern ordinary finite-field varieties. CM descent to a
number field, good reduction for the resulting CM object, the
Shimura–Taniyama valuation formula, and the virtual PEL realization
are further inputs to be stated for this route.

**E2. Reduction of a special point.** Choose a Hodge homomorphism
through \(T_{\mathbb R}\) in the required real conjugacy class and
a compatible complex PEL tuple with CM action by \(M\).
Its analytically defined special point must be algebraic at the
chosen level, over a number field with the CM action and the level
data defined there. Extend it over the trait by A3 and reduce the
universal abelian tuple together with its CM action. This uses the
extension of the CM endomorphisms across good reduction, up to isogeny.
The chosen type and place must give the
valuations prescribed by \(\gamma_0^{-1}\) via Shimura–Taniyama.
In particular, the CM-type choice has to meet the Harris determinant
condition and the slope requirements for the given triple.
Over a common residue extension, after reconciling powers and
the prime-to-\(p\) multiplier, the ratio of the two Weil
Frobenius elements is a unit at every finite place with absolute
value one at every complex place. It is a root of unity in \(M\),
of norm one to \(M^+\). Twisting the reduced polarized object
by that automorphism adjusts the Frobenius. For the required
statement one must descend back to the specified virtual
Frobenius period and realize \(\gamma,\delta\), including the
case \(c_0\ne1\). Properness supplies the integral extension
of the point once its algebraicity, type and place are established.
See [JAMS], pp. 392, 398–400, 408–409, 437–440, and [Tate352],
Lemma 5 and its proof, pp. 103–107.

The complex point comparison
`cmHarrisComplexModuliEquiv` in
`Langlands.Shimura.PEL.HarrisTaylorCMComplexModuliPoints` is constructed
from the representability and complex moduli inputs. The choice
and algebraicity of the special point with the prescribed local type,
and the compatible Frobenius twist and descent, are inputs to be
stated. Both E1 and E2 use the stated
`Langlands.AbelianScheme.ComplexTorusAlgebraizationStatement` in
`Langlands.AbelianScheme.ComplexRiemannStatement` for passage from a
torus with a Riemann form to an abelian variety. To carry the analytic
rational algebra action to that variety, use the stated
`Langlands.AbelianScheme.ComplexTorusFullFaithfulnessStatement` in
`Langlands.AbelianScheme.ComplexRiemannStatement`. The implemented
`Langlands.AbelianScheme.ComplexExponentialSystem.liftRationalAction` in
`Langlands.AbelianScheme.ComplexRationalLift` takes full faithfulness
and the premise that each algebra element sends integral periods
into their rational span. It lifts the action on the complex Lie
coordinates to the rational endomorphism algebra. See [Tate352],
Lemma 4, p. 103, for the construction of the CM abelian variety with
its action. Both routes use the Dieudonné tangent input of §6. The
polarization comparison is
`Langlands.AbelianScheme.ComplexPolarizationRiemannStatement` in
`Langlands.AbelianScheme.ComplexPolarizationRiemannStatement`, stated,
with a conditional reduction from Appell–Humbert in
`Langlands.AbelianScheme.ComplexPolarizationRiemannReduction`.
The two routes have the same occurrence endpoint.

## 8. The seams of the reduction

**Models and Frobenius powers.** At the good primes of §4, use the
prime-local datum with the lattice stabilizer of the unramified chart.
Let \(v_\theta\) and \(v_{\rm cnt}\) be the places defined by \(\theta\)
and \(\theta_{\rm cnt}\) at the distinguished embedding. The proved
`harrisPlace_conjugatedBase` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry` identifies them as
conjugate places. The residue field comparison
`cmConjugatePlaceResidueIso` and the model comparison
`cmConjugatePlaceClosedModelIso` in
`Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceTrait` identify their
residue fields and the corresponding base changes of the models.
Here \(j_{\rm Reflex}=f_{v_{\rm cnt}}j/f_{\rm cnt}\), where \(f_{v_{\rm cnt}}\)
is the residue degree of the count place and \(f_{\rm cnt}\) the local
reflex degree at \(\theta_{\rm cnt}\). The proved
`harrisReflexExtensionDegree` in
`Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry` gives
\(r_{\rm cnt}=f_{\rm cnt}j_{\rm Reflex}=f_{v_{\rm cnt}}j\).
Under the target's rank hypothesis,
`localDegree_eq_inertiaDegree_harrisCM` in
`Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison` gives
\(r_{\rm tar}=f_{v_\theta}j=r_{\rm cnt}\).
The residue field isomorphism respects the corresponding power map.
Use specialization and the normalized trace comparison of §3, then
pass from the normal refinement to the tame Hecke levels. The passage to
the stalk sums of §2 requires compatibility of both legs, their
coefficient maps and the geometric Frobenius twists over the conjugate
traits. See [JAMS], pp. 389–393, 398–400, and [Inv], pp. 661–662.

**Classical conventions for the count.** In [JAMS], §§14
and 16, let \(\Phi=\delta_{\rm fr}\sigma\) in the frame group
\(\operatorname{Aut}_B(V)\) of similitudes, with \(\sigma\) arithmetic
Frobenius. The lattice calculation first tests \(K_r^{\rm fr}\sigma(a)K_r^{\rm fr}\)
and then \(K_r^{\rm fr}aK_r^{\rm fr}\), where \(a=\mu(p^{-1})\) has
multiplier \(p^{-1}\) of valuation \(-1\). The second expression follows by
changing variables by \(\sigma\) and using the twisted conjugacy of
\(\sigma^{-1}(\delta_{\rm fr})\) and \(\delta_{\rm fr}\), with the
volume-one ambient measure and centralizer measure transported along
the changes of variables. The count uses the frame transporter
described in §2 and the inverse-opposite identification implemented by
`CompactOpenLevel.inverseOppositeContinuousEquiv` in
`Langlands.Shimura.PEL.HarrisTaylorCMCoefficientReduction`. In the
ordinary group the representative specified by
`KottwitzLocal.IsHodgeRepresentative` in
`Langlands.Shimura.Unitary.KottwitzLocalTestDatum` has multiplier \(p\).
To apply the classical calculation in C′, identify its lattice test
with the support of \(\phi_{\rm cnt}\) and compare the rational and
away entries, the twisted entry and its ordered norm, and the
coefficient trace and quotient measures in the two conventions.
See [JAMS], pp. 419–424, 430–434, 437–442, and [Inv], p. 662.

**Comparison of the count and target tests.** For
\(a\in\{{\rm cnt},{\rm tar}\}\), use the arithmetic twist of \(D_a\) and
its own extension. Define
\[
P_a(s)=
\sum_{[\delta]_{\sigma_a}:\,N_{\sigma_a}(\delta)\sim\gamma_{0,p}}
      TO^{\,a}_\delta(\phi_a),
\]
where \(s=[\gamma_0]\) is a regular elliptic rational stable class and
\(\sim\) is local geometric conjugacy. Each sum uses its own
volume-one level and quotient measures.

In the matrix factor selected by \(\theta\circ i\),
`KottwitzLocal.GeometricChart` and `KottwitzLocal.IsHodgeRepresentative`
in `Langlands.Shimura.Unitary.KottwitzLocalTestDatum` give \(n(i)\)
entries \(p\) for the target representative \(g\). The count chart
labels that factor by the conjugate embedding \(\bar i\). The proved
`harrisCharts_hodgeFunction_add_conjugate` in
`Langlands.Shimura.Unitary.KottwitzHarrisComparison` gives
\(n(\bar i)=n-n(i)\). Since \(\nu(g)=p\), the count representative
in that matrix factor is \(\nu(g)g^{-1}\) up to permutation of the
diagonal entries. For an imaginary quadratic field, \(n=3\), \(p\)
split and \(j=1\), this gives determinant valuations \(1\) and \(2\)
for the count and target respectively in the factor at the
distinguished embedding, with both extensions of degree one.
Determinant valuation is invariant under hyperspecial multiplication
and geometric conjugacy in that factor.

The separate input
`CMHarrisKottwitzRegularCountTestComparisonStatement` in
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison`
is an identity of the two weighted regular sums of §§2–3 after
transport, with \(|\ker^1(\mathbb Q,G)|\) taken out of the count as in
§3. The transport of the triple and its ordered norm, the away Hecke
label, the coefficient character, the multiplier convention, the
quotient measures and the Frobenius place are examined in
[The point-count test and the Lefschetz geometric test on the Harris CM tower](kottwitz-count-target-test-comparison.md).
In the split rank-three example there, the two original regular sums
differ. The comparison uses the spherical match for the count datum at
the conjugated embedding. The endpoint deduction for the original target
test is conditional on the stated identity of weighted sums.
The passage from (5.1) to (5.2) in
[Inv], pp. 662–663, uses matching for the test occurring in the count.
See [JAMS], pp. 430–433 and 442, for the lattice test and count.

## 9. Table

Library declarations and proof status are checked at Library snapshot
`66dbe8327b60935c7f348e2205bf5305db9cd206`. “Proved” includes an
implemented comparison or equivalence under its displayed hypotheses.
“Absent” refers to the exact item in the first column.
Planned declarations are identified by their intended modules.

| Item | Declaration and module | Source and printed pages | Inputs | Status |
| --- | --- | --- | --- | --- |
| Regular-support restriction | `HasRegularSupportAt` in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularSupport`. `KottwitzLocal.IsRegularAtPlace`, `RegularStableOrbitalMatchingIdentity` and `RegularAtPlaceRationalStatement` in `Langlands.Shimura.Unitary.KottwitzRegularStableMatching` | [JAMS] pp. 419–423, [Inv] pp. 660–663 | reduced characteristic polynomial at \(w\), matching and \(p\ne q_0\) | absent |
| C′ regular covolume count | to be stated | [JAMS] pp. 432–442 | A1–A2, triple occurrence and multiplicity, §8 transport of the classical count conventions | absent |
| D′ regular regrouping | to be stated | [Inv] pp. 659–660, [JAMS] pp. 441–442 | N, torus quotient measures, `GeometricSide.value` in `Langlands.Shimura.PEL.HarrisKottwitzGeometricSide` | absent |
| N rational representatives and multiplicity | to be stated for occurrence. `adelicallyConjugateClassesEquivRelativeHasseKernel`, `Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses`, gives the multiplicity in an occupied class | [Inv] pp. 658, 660, [AT] pp. 19, 51–52, 157–160 | quadratic norm quotients, reciprocity, centre surjectivity and smooth connected centralizer | occurrence absent, fibre comparison proved |
| S regular signs and geometric comparison | `KottwitzLocal.CommutativeCentralizerSignStatement` in `Langlands.Shimura.Unitary.KottwitzRegularCentralizerSign` and the regular sum comparison of §8 | [Signs] pp. 289–290, 296–297, [Inv] pp. 659, 662–663 | real sign proofs of §1, torus signs at finite places, compatible measures, regular matching and the §8 comparison | absent as a combined comparison |
| A1 separated finite-type representability | to be stated | [JAMS] pp. 389–392, [Lan] pp. 109–110 | bounded PEL tuples over fine polarized moduli | absent in this form, with the stronger smooth statement in §4 |
| A2 finite étale level maps | `IntegralLevelMapFiniteEtaleStatement`, `Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability` | [JAMS] p. 392 | representing schemes and sufficiently small levels | finiteness and étaleness stated |
| A3 smoothness and properness at almost all primes | to be stated | [JAMS] pp. 389–393, 398–400, [EGA3] pp. 37–38, [EGA4] p. 75 | A1–A2, surjectivity by geometric level lifting, one representing spread, generic smoothness and properness, A4 | absent |
| A4 generic fibre | `GenericFibreComparisonStatement` in `Langlands.Shimura.PEL.HarrisKottwitzGenericFibre` and `genericFibreComparison` in `Langlands.Shimura.PEL.HarrisKottwitzGenericFibreProof` | [JAMS] pp. 389–393, 398–400 | supplied lattice stabilizer, rational product level, CM-conjugate reflex base | proved |
| B1 cohomology comparison | `Langlands.Geometry.LambdaAdicRealization` | [SGA] pp. 84–85 | lisse reduction system, coefficient and operation comparisons | absent |
| B2 correspondence comparison | to be stated | [Var] pp. 8–10, [JAMS] pp. 392–393 | B1, finite étale first leg, Frobenius and coefficient transport | absent |
| B3 contraction and isolation for an étale first leg | to be stated | [Var] pp. 8, 17, 19, [SGA] p. 88 | étale-fibre restriction, Frobenius ideal and transversality calculations | absent in this form |
| B4 local term for the twisted correspondence | to be stated | [Var] pp. 17–18, [SGA] p. 88 | B1–B3, open restriction, package contraction and point normalization | absent in this form |
| B5 Lefschetz assembly | `FrobeniusCorrespondenceLefschetzStatement`, `Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz` | [Var] pp. 9–11, 20–21, [JAMS] pp. 375–376 | B1–B4, package Lefschetz–Verdier and alternating trace | stated |
| §6 virtual objects | to be stated | [JAMS] pp. 402–405 | prime-to-\(p\) virtual descent, \(B\)-action and \(c\)-polarization | absent |
| §6 genuine Frobenius power in the virtual Frobenius algebra | to be stated | [JAMS] Lemma 10.6, pp. 405–406 | semisimple virtual Frobenius, finite-field descent, Weil absolute values and prime-to-\(p\) virtual comparison | absent |
| §6 Tate at \(\ell\ne p\) | `Langlands.AbelianVariety.TateTheoremStatement`, `Langlands.AbelianVariety.FiniteField.TateTheoremStatement` | [Tate66] pp. 134–136, [JAMS] pp. 405–406 | commutation with a genuine Frobenius power, scalar extension of the finite-field comparison, virtual commutant on a product for Hom | ordinary form stated, virtual form absent |
| §6 Dieudonné theory | `Langlands.PDivisibleDieudonneStatement`, `Langlands.Geometry.FormalGroup.DieudonneStatement` | [WH] pp. 524–525, [JAMS] pp. 403–404, 407 | perfect-field \(p\)-divisible groups, duality and base change | stated |
| §6 Dieudonné tangent comparison | to be stated | [JAMS] pp. 403–404, 430–432, [Tian] pp. 408–409 | Verschiebung comparison \(M_{\rm D}/F M_{\rm D}\simeq\omega_A^{(p)}\) with the twisted endomorphism action, determinant on \(\sigma^{-1}(\Phi\Lambda/\Lambda)\) | absent |
| §6 triple of a point | to be stated | [JAMS] pp. 418–424, 428–429 | Tate frames, Dieudonné realization, involution-preserving embedding | absent |
| §6 one isogeny class | to be stated | [JAMS] pp. 429–434, 441 | A1–A2, determinant and lattice comparison, stalk action | absent |
| §6 multiplicity of a triple | to be stated | [JAMS] pp. 434–436 | polarized virtual descent, local triviality in \(H^1(\mathbb Q,T)\) | absent |
| §7 occurrence of a regular triple | to be stated | [JAMS] pp. 437–440 | E1 or E2 and the common local realization | absent |
| §7 auxiliary character of the reference object and its vanishing | to be stated | [JAMS] pp. 415–418, 423–429 | local polarized realizations, Morita reduction and the rank-one CM calculation | absent |
| E1–E2 local realization by changing polarization | to be stated. `Langlands.ClassFieldTheory.Global.quadraticIdeleNormObstruction_eq_one_iff` in `Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction` gives the idelic principal representative criterion | [JAMS] pp. 434–435, 439–440, [AT] pp. 51–52, 157–160 | auxiliary character vanishing, trivial triple invariant, torus localization with scalars and the §6 classification | absent in the PEL form, idelic criterion proved |
| E1 ordinary Honda–Tate input | `Langlands.AbelianVariety.HondaTateClassificationStatement`, `Langlands.AbelianVariety.FiniteField.HondaTateStatement` | [Honda] pp. 83–84, 88–91, [Tate352] pp. 96, 102–107, [JAMS] pp. 408–410 | CM action and polarization, descent, good reduction, valuation formula, §6 tangent comparison | stated, with virtual PEL existence still absent |
| E2 special-point construction and Frobenius | to be stated | [JAMS] pp. 392, 398–400, 437–440, [Tate352] pp. 103–107 | complex points and algebraicity, CM action and polarization, A3, valuation formula, twist and descent, §6 tangent comparison | absent |
| E1–E2 Riemann algebraization | `Langlands.AbelianScheme.ComplexTorusAlgebraizationStatement`, `Langlands.AbelianScheme.ComplexRiemannStatement` | [Tate352] pp. 102–103, [Honda] pp. 87–89 | complex torus with integral Riemann form | stated |
| E1–E2 rational action on the algebraization | `Langlands.AbelianScheme.ComplexTorusFullFaithfulnessStatement` in `Langlands.AbelianScheme.ComplexRiemannStatement` and `Langlands.AbelianScheme.ComplexExponentialSystem.liftRationalAction` in `Langlands.AbelianScheme.ComplexRationalLift` | [Tate352] Lemma 4, p. 103 | actual period lattice and preservation of its rational span by the action | full faithfulness stated, action lift implemented under its premises |
| §8 specialization and normal-refinement trace | `cmHarrisLambdaSpecializationIso` and `cmHarrisLambdaSpecializationIso_geometricFrobenius` in `Langlands.Shimura.PEL.HarrisKottwitzAdicSpecialization`, `cmHarrisNormalLefschetz_trace` in `Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzTrace`, and `cmHarrisNormalLefschetzFormula` in `Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzFormula` | [JAMS] pp. 375–376, 392–393, [Inv] pp. 661–662 | smooth proper trait models with extending torsion diagrams, normal cover with deck action, Hecke transporter lift, coefficient scalings and §5 for the fixed-point equality | comparisons proved under the model hypotheses, fixed-point formula conditional on §5 |
| §8 conjugate traits and Frobenius degrees | `harrisPlace_conjugatedBase` and `harrisReflexExtensionDegree` in `Langlands.Shimura.PEL.HarrisKottwitzPointCountGeometry`, `cmConjugatePlaceClosedModelIso` in `Langlands.Shimura.PEL.HarrisKottwitzConjugatePlaceTrait`, and `localDegree_eq_inertiaDegree_harrisCM` in `Langlands.Shimura.Unitary.KottwitzFrameHarrisCMComparison` | [JAMS] pp. 389–393, 398–400, [Inv] pp. 661–662 | CM conjugation, unramified prime, target rank hypothesis, Hecke and coefficient compatibilities on the traits | place, model and degree comparisons proved |
| §8 classical lattice test and triple transport | to be stated in the Harris PEL form | [JAMS] pp. 419–424, 430–434, 437–442 | lattice chart and determinant condition, inverse-opposite identification, ordered norm, away labels, character and quotient measures | absent as a combined comparison |
| §8 count-to-target regular sum comparison | `CMHarrisKottwitzRegularCountTestComparisonStatement` in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison` | [JAMS] pp. 430–433, 442, [Inv] pp. 662–663 | identity after transport of the two regular sums with their weights, with the transport specified in `notes/harris/kottwitz-count-target-test-comparison.md` | absent |
| Regular-support Lefschetz endpoint | `CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement` in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetz`, beside `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement` | [Inv] pp. 658–663, [JAMS] pp. 440–442 | §§1–5 and the §8 comparisons, including the comparison of the two tests | absent, with the full statement in `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSides` |

## Sources

- **[JAMS]** R. Kottwitz, *Points on some Shimura varieties over finite
  fields*, J. Amer. Math. Soc. 5 (1992), pp. 373–444.
  `kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
  [Published paper](https://doi.org/10.2307/2152772)
- **[Inv]** R. Kottwitz, *On the λ-adic representations associated to
  some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 653–665.
  `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
  [Published paper](https://doi.org/10.1007/BF02100620)
- **[Signs]** R. Kottwitz, *Sign changes in harmonic analysis on reductive
  groups*, Trans. Amer. Math. Soc. 278 (1983), pp. 289–297.
  `kottwitz-1983-sign-changes`, SHA-256
  `9bdbf64858d46793ef9177c0ff542c78c885d4f5519d8dd742fe7418aea3980c`.
- **[AT]** E. Artin and J. Tate, *Class Field Theory*, 2009 ed., Ch. VI,
  Theorem 2, p. 19, Ch. VII, Corollary 2 and Theorem 10, pp. 51–52,
  and Ch. XIV, pp. 157–160.
  `artin-tate-2009-class-field-theory`, SHA-256
  `af7ba934904a3c10012e6fd326cea493ffb6200d885d97583277bb45f935c3dd`.
- **[Lang]** S. Lang, *Algebraic groups over finite fields*, Amer. J.
  Math. 78 (1956), Theorems 1–2 and the corollary, pp. 556–558.
  `lang-1956-algebraic-groups-over-finite-fields`, SHA-256
  `665286caefaa894cf789f3b4ce3027accdf4d583836e8b13aafeab744373b44d`.
- **[Lan]** K.-W. Lan, *Arithmetic compactifications of PEL-type
  Shimura varieties*, revised dissertation, Ch. 2, pp. 109–110.
  `lan-2008-pel-thesis-revision-2021`, SHA-256
  `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079`.
- **[EGA3]** A. Grothendieck and J. Dieudonné, EGA IV, third part,
  Publ. Math. IHÉS 28 (1966), 8.10.5, pp. 37–38.
  `ega-iv3-grothendieck-dieudonne-1966`, SHA-256
  `f365212b38f20608ba34c21ae3ee40bbae1b42d9d3dff01a85356f9cc819c23e`.
  [Published volume](https://www.numdam.org/item/PMIHES_1966__28__5_0/)
- **[EGA4]** A. Grothendieck and J. Dieudonné, EGA IV, fourth part,
  Publ. Math. IHÉS 32 (1967), 17.7.8, p. 75.
  `grothendieck-dieudonne-ega-iv4-1967`, SHA-256
  `b4277fb99c6edf8feec5b01f54368e4b8521bcd52871316c0edf6ff4ae69389e`.
  [Published volume](https://www.numdam.org/item/PMIHES_1967__32__5_0/)
- **[SGA]** P. Deligne, *Cohomologie étale* (SGA 4½), LNM 569 (1977),
  Rapport sur la formule des traces, pp. 84–88.
  `deligne-1977-sga4-half-cohomologie-etale`, SHA-256
  `fb2939521f4c0ea0cdd55a90bec2e618e32fb433c78b194e705c6d989f4e42a6`.
- **[Var]** Y. Varshavsky, *Lefschetz–Verdier trace formula and a
  generalization of a theorem of Fujiwara*, arXiv:math/0505564v2,
  printed pp. 8–11, 17–21 in the retained version.
  `varshavsky-2005-lefschetz-verdier-arxiv-v2`, SHA-256
  `8b4cb7ee9b1726cc998fc4d952a2542576e85ebe21e70b0f5c9f31c4682b8ac6`.
  [Retained version](https://arxiv.org/abs/math/0505564v2)
- **[Weil]** *weil-conjectures*,
  `formal-arithmetic-geometry-weil-conjectures-a25955c`, commit
  `a25955cde4f85f67bef3149a6efc3efe20c22132`. The source files are
  `Correspondence.lean`, `LocalTermLocality.lean`,
  `SupportedRestriction.lean`, `ContractingLocalTerm.lean`,
  `PointNormalization.lean` and `LefschetzVerdier.lean` in
  `WeilConjectures/TraceFormula/`, located by declaration in §5.
- **[Tate66]** J. Tate, *Endomorphisms of abelian varieties over finite
  fields*, Invent. Math. 2 (1966), pp. 134–144.
  `tate-1966-endomorphisms-abelian-varieties`, SHA-256
  `47f284526522fb48840e1a1383b9bfc0bfc3f6aded39db6119a34a6e02214b87`.
- **[WH]** W. Waterhouse, *Abelian varieties over finite fields*,
  Ann. Sci. Éc. Norm. Supér. 2 (1969), pp. 521–560.
  `waterhouse-1969-abelian-varieties-finite-fields`, SHA-256
  `7be2bf9dde45454afa3dd9a0ea1ba05acbe952b6b573a0c37c2b1b8f0cccbb47`.
- **[Tian]** Y. Tian, *p-Adic Monodromy of the Universal Deformation of a
  HW-Cyclic Barsotti-Tate Group*, Documenta Math. 14 (2009), §3.1,
  pp. 408–409. `tian-2009-hw-cyclic-barsotti-tate`, SHA-256
  `1b91502547c88e2ae31e1992bfa72bdf35af507cd17f5f490b637982b11961e1`.
  [Published paper](https://emis.de/ft/10205)
- **[Honda]** T. Honda, *Isogeny classes of abelian varieties over
  finite fields*, J. Math. Soc. Japan 20 (1968), pp. 83–95.
  `honda-1968-isogeny-classes-abelian-varieties`, SHA-256
  `107c955a532832b458e822663e6307e46cb7df9caf11479eaaa3b9838f1536a7`.
  [Published paper](https://doi.org/10.2969/jmsj/02010083)
- **[Tate352]** J. Tate, *Classes d'isogénie des variétés abéliennes sur un
  corps fini* (d'après T. Honda), Séminaire Bourbaki, Exposé 352,
  pp. 95–110. `tate-1968-classes-isogenie-bourbaki-352`, SHA-256
  `a23d9cd18c2ccc155285428ca02f284bc546711c9eb9fe43555dd020fdd328f3`.
  [Published exposé](https://www.numdam.org/item/SB_1968-1969__11__95_0/)
