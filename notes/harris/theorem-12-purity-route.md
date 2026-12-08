# Harris 1998 Theorem 1.2 with multiplicity via purity

The endpoint is `RightFrame.HarrisEvenGeometricMultiplicityUniverseZeroStatement`.
Clozel's transfer supplies a cohomological automorphic finite part on the division
similitude group. Kottwitz's argument constructs its Galois representation from
Frobenius traces at a refined finite level. Regular support at a single auxiliary
place keeps the Lefschetz calculation within the regular stable classes. The
[companion route](theorem-12-multiplicity-route.md) gives the common division datum,
the transfer, and the passage from the geometric endpoint to Harris's theorem.
See [H] p. 185, [Cl] §5, pp. 141–144, and [Inv] §§1, 3–6, pp. 655–664.

Write \(F\) for the CM field, \(K\) for the coefficient number field, and
\(j:K\hookrightarrow\mathbf C\) for the coefficient embedding. Write \(n\)
for the rank of the general linear group, \(d=n-1\) for the Shimura dimension,
and \(K_U\) for the subgroup of the ordinary level. The auxiliary rational
prime is \(q_0\), with a chosen place \(w\) of \(F\) above it. At a good prime
\(p_0\) the embedding \(\theta:\mathbf C\hookrightarrow\overline{\mathbf Q}_{p_0}\)
selects \(v\) above \(p_0\), with residue cardinality \(q_v\) and geometric
Frobenius \(\Phi_v\). Use \(k>0\) for a Frobenius exponent and \(w_\rho\)
for the integer giving the central weight of the coefficient representation.

## 1. Lefschetz numbers and automorphic traces

With the small level in product form at \(p_0\), a finite Hecke combination
\(h\) factors as \(h^{p_0}\otimes\mathbf 1_{L_p}\) at almost all \(p_0\), with
\(\operatorname{vol}(L_p)=1\). Its Lefschetz number \(L(h,k)\) is the
alternating trace of \(h\Phi_v^k\) on the \(\lambda\)-adic level
cohomology. The point count uses \(h^{p_0}\) and its local twisted
Frobenius test in a sum over Kottwitz triples, as in [Inv] (5.1).
Kottwitz obtains (5.2) by matching the test in that count.
For the Harris route, assume the weighted comparison in (g) and
use the matching pair \(B\) for the datum specified by the
comparison. Write \(f_k\) for the spherical function `B.fj`, indexed
by the generic Frobenius power \(k\). The weighted comparison,
regular stable matching and covolume regrouping give the analogue
of (5.2) with this \(f_k\). Lemma 4.1 and the trace formula (4.1)
give the spectral expression (5.3).

On the real side use the packet average for the coefficient central
character, fixed throughout the calculation. Lemma 3.2 reads its
trace as \(1/N\) times the relative Lie-algebra Euler–Poincaré
characteristic, with \(N>0\) the packet size times the real component
count. Write \(A(h,k)\) for the alternating trace of \(h\circ f_k\)
on **automorphic cohomology** at the same level, for one canonical
copy. The normalization is

\[
 N\,L(h,k)=H\,A(h,k),\qquad H=|\ker^1(\mathbf Q,G)|.
\]

Here \(H\) is the multiplicity of the full moduli count relative to
one canonical copy, as in [JAMS] (19.5)–(19.6), p. 442.
Both traces are read in \(\mathbf C\) using the coefficient embeddings.
This comparison uses the special-fibre Lefschetz formula on the
geometric side and relative Lie-algebra cohomology on the automorphic
side. See [Inv] §3, Lemmas 3.1–3.2, pp. 658–660, §4, pp. 660–661,
and §5, pp. 661–664.

**(f)** A term surviving at \(w\) has its rational component conjugate
there to an element of the regular support. Regularity of that component
allows the use of `KottwitzReal.HasRegularStableOrbitalValues` both for
the individual real tests and for their average. The local stable
matching at \(p_0\) is likewise restricted to regular semisimple elements,
on every unramified chart. The split-chart identity supplies the split
case, and the regular spherical fundamental lemma supplies the input
for all charts, including the nonsplit ones. The comparison of
Lemma 4.1 then takes place with torus centralizers. The conjugations
identifying their inner forms descend canonically because inner
automorphisms of a torus are trivial. The local centralizer signs are
all \(+1\). This canonical transport of Haar measures gives the
covolume identity that the general volume inputs
`UnitarySimilitudeInnerTwistCovolumeStatement` and
`SimilitudeCongruenceVolumeOrderIndependenceStatement` address
in the unrestricted calculation.

**(g)** The test at \(w\) detects separability of the reduced
characteristic polynomial over \(F\). A nonzero discriminant at \(F_w\)
is nonzero over \(F\), so the rational component is regular and it
remains regular at each of the other local and real realizations.
The regular point count and stable regrouping use quotient Haar
covolumes with counting measure on the rational subgroup and
compatible centralizer measures in both sums.

The rational-class calculation uses the triviality of
\(\mathfrak K(T)\) for these centralizers in [Inv] §2, Lemma 2, p. 658.
The Library input on rational representatives realizes the local
unitary conjugacies under its multiplier and almost-everywhere
hypotheses. Once a rational representative of an adelic class is
given, the remaining rational classes in that fibre are counted by the
relative kernel
\(\ker[\ker^1(\mathbf Q,T)\to\ker^1(\mathbf Q,G)]\). This fibre count
is used inside the covolume sums. See [JAMS] §19, (19.2)–(19.5),
pp. 440–442, and [Inv] (5.1)–(5.2), pp. 661–663.

For the count let \(\theta_{\mathrm{ref}}=\theta\circ\mathrm{conj}\)
and let \(v_{\mathrm{ref}}\) be the place it selects via the
distinguished embedding. The count datum is at
\(\theta_{\mathrm{ref}}\) with exponent

\[
 k_{\mathrm{ref}}=\frac{k[\kappa(v_{\mathrm{ref}}):\mathbf F_{p_0}]}{d_{\mathrm{ref}}},
\]

where \(d_{\mathrm{ref}}\) is the local reflex degree at
\(\theta_{\mathrm{ref}}\). The test extension has degree
\(d_{\mathrm{ref}}k_{\mathrm{ref}}=k[\kappa(v_{\mathrm{ref}}):\mathbf F_{p_0}]\).
Conjugation of the rational CM base pulls the count trait back to
\(v\), and the residue-field isomorphism carries the \(k\)-th
geometric Frobenius class to \(\Phi_v^k\). When \(n\geq 3\) or the
totally real subfield \(F^+\) has a second real place, the local
reflex degree is the inertia degree, so \(k_{\mathrm{ref}}=k\).

The target statement takes its matching datum at \(\theta\) with
exponent \(k\). For \(F\) imaginary quadratic, \(n=3\), \(p_0\)
split and \(k=1\), the two geometric charts assign complementary
Hodge ranks in the factor selected by \(\theta\) at the distinguished
embedding. The ordinary count and target double cosets have
determinant valuations \(1\) and \(2\) there, respectively. The
twist and ordered norm are the identity at this exponent. In that
factor the regular element \(\operatorname{diag}(p_0,1,1+p_0)\),
with the other factor determined by the multiplier \(p_0\), is
in the count coset. Its orbital integral of the count test is
positive because the orbit meets the open support. The target
orbital integrals vanish on that stable class by invariance of
the determinant valuation.

The proposed input `RightFrame.CMHarrisKottwitzRegularCountTestComparisonStatement`
in `RightFrame/HarrisTaylorCMKottwitzRegularCountTestComparison.lean`
compares the full weighted regular count and geometric sums. It
requires explicit transport of the rational, away and twisted
conjugacy labels, including the ordered norms. The transport carries
the away test and its Hecke labels through \(g\mapsto(g^{-1})^{\mathrm{op}}\),
and accounts for the local Frobenius test, coefficient trace,
centralizer quotient measures and covolumes in the two conventions.
It includes the multiplier convention of the lattice test at \(p_0^{-1}\)
and the ordinary representative at \(p_0\). A termwise comparison
with fixed rational and away labels requires justification that the
transport fixes those labels and their weights. If the matching
uses the transported count test, the spherical function \(f_k\)
must be computed for that datum. The generic trace remains at
\(v\) by the place transport above. See [JAMS] §16, pp. 430–433
and (19.3)–(19.5), pp. 441–442, and [Inv] pp. 662–663.

## 2. Automorphic isolation by an element with regular powers

Choose \(q_0\) split with a hyperspecial level and spherical transfer
there, and refine at the component \(w\). Put \(I=1+\varpi
M_n(\mathcal O_{F_w})\) in the split \(GL_n(F_w)\) factor.

**(a)** For a strictly decreasing integral cocharacter \(\nu\), put
\(t_\nu=\operatorname{diag}(\varpi^{\nu_1},\dots,\varpi^{\nu_n})\).
The identity-twist specialization of the regular elementary
double-coset lemma for `regularElementaryCompactOpenSubgroup`
\(=T(\mathcal O_{F_w})I\) puts each element of the larger double coset
in a conjugate of a diagonal unit coset with distinct valuations.
In particular all elements of \(I t_\nu I\) are regular. With the
Iwahori factorization of \(I\), \(t_\nu\) contracts the upper part and
its inverse contracts the lower part. For strictly decreasing
\(\nu,\mu\) the factorization absorbs the middle \(I\) into the outer
subgroups, giving \(I t_\nu I t_\mu I= I t_{\nu+\mu} I\).
The characteristic functions normalized to have integral one act
on \(I\)-fixed vectors by compression. Their products give the
compression for \(t_{\nu+\mu}\). Thus the span of these functions
is a commutative nonunital algebra, closed under every positive
power, with regular support. Tensor with the Hecke algebra away
from \(w\). See [Lab] §2, pp. 520–522, and [Cas] Lemma 4.1.5,
p. 39, for the double-coset product, and Proposition 4.1.4,
pp. 38–39, and Lemma 4.1.7, p. 39, for compression.

Two other operations explain the choice of \(I\). A fixed local
operator at \(w\) while taking powers away from \(w\) leaves a
weighted trace \(\operatorname{tr}(B\Phi_v^k)\) with a residual
operator \(B\). Purity constrains the eigenvalues of Frobenius and
leaves the traces of \(B\) on the Frobenius eigenspaces undetermined.
The hyperspecial conjugation saturation in
`regularElementaryTest` can also lose regular support
under convolution. For instance, in split \(GL_2\) it contains both
\(\operatorname{diag}(\varpi,1)\) and its permutation conjugate.
The square has support at their central product \(\varpi\,1\).

**(b)** At the refined level \(U'\) the finite-dimensional automorphic
cohomology is in degree \(d\) for regular highest weight, and the
full Hecke action is semisimple. On restriction to the algebra just
constructed, take simple composition factors. The nonnilpotence of
the compression on \(I\)-fixed vectors of a spherical irreducible
representation supplies a factor \(S\) of the chosen transfer with
nonzero local action. The local argument uses Jacquet localization
and the nonzero minimal Jacquet module of a spherical representation.
On \(S\), the commutative local algebra acts through a character and
the fixed vectors away from \(w\) carry the simple module for the
other factor. The argument works with any such character and allows
repeated local exponents.

Density on the finite set of simple factors gives one \(h_1\) with a
rank-one idempotent on \(S\) and zero on the other isomorphism
classes. It can be taken in the nonunital algebra because its image
on \(S\) is a nonzero ideal in the full matrix algebra. For each
\(m\geq1\), \(h_m=h_1^m\) has regular support, and on the simple
factors the trace is computed with the same idempotent. Isomorphic
copies, including those from other automorphic finite parts with the
same restricted factor, contribute the same spherical trace at good
\(p_0\). Their total multiplicity \(e\) is a positive integer.
Trace additivity along the composition filtration gives
\((-1)^d e\) times the trace of \(f_k\) on the spherical line of
\(\pi_{p_0}\). This adapts the finite-module isolation of [Inv] §4,
Lemma 4.2, pp. 660–661, and the spectral calculation in §5,
pp. 663–664.

**(e)** The refinement satisfies
\(K_{U'}=K_U\cap(L_q\times G(\mathbf A_f^{q_0}))\), where \(L_q\)
sets the chosen subgroup at \(q_0\). For \(p_0\ne q_0\), the
intersection can be taken entirely in the prime-to-\(p_0\)
factor of \(K_U=L_p\times K^{p_0}\). The \(p_0\)-factor is still
\(L_p\). This transports the product chart required by
`RightFrame.IsClozelSimilitudeTransfer` and lets the local spherical
trace at the refined level be evaluated on the original
\(\pi_{p_0}^{L_p}\).

## 3. A Galois-invariant generalized eigenspace

Use the isomorphism \(\iota_\ell:\mathbf C\simeq\overline{\mathbf Q}_\ell\)
to transport the coefficients of \(h_1\) to level cohomology.
In each degree \(i\) let \(T_i\) be its action on the
\(\overline{\mathbf Q}_\ell\)-space \(N^i\), and set
\(E^i=\operatorname{GenEig}_1(T_i)\). The level Hecke action
commutes with Galois, so \(E^i\) is invariant under the whole
Galois group. The isolation argument computes the alternating trace
of \(\Phi_v^k\) on the \(E^i\) using the traces of \(T_i^m\Phi_v^k\)
on the \(N^i\). Large powers kill the zero generalized eigenspaces.
The finite system for the other eigenvalues separates the contribution
of \(1\), since the comparison on the automorphic side is constant
in the positive power \(m\). This is the graded isolated-trace
argument applied to the comparison underlying [Inv] (5.5)–(5.6),
p. 663.

**(c)** The exceptional set in step 1 depends on the Hecke element.
Fix \(\ell\) and the refined level. If \(D=\sum_i\dim N^i\), the
bounded isolated-trace lemma uses the powers with \(D<m\leq 2D+1\).
The union of exceptional sets for the finitely many double cosets in
these powers is finite. Adjoin the exceptional primes for isolation,
purity, the product charts and the transfer, and exclude \(q_0,\ell\).
The resulting comparison holds for all positive Frobenius powers \(k\)
at each remaining prime.

**(d)** The comparison in step 1 is over \(K\). Apply it to each
single double coset in those finite supports, with coefficient one.
Linearity and scalar extension assemble the identities with the
complex coefficients of \(h_m\), read through \(\iota_\ell\) on the
Galois side. Multiplicativity identifies those Hecke actions with
the powers \(T_i^m\). The finite exceptional set is therefore
obtained from rational-coefficient applications of the Lefschetz
comparison.

## 4. Weights and the representation with multiplicity

**(h)** Take the place \(\lambda\) of \(K\) induced by
\(\iota_\ell\circ j\), let
\(f:K_\lambda\hookrightarrow\overline{\mathbf Q}_\ell\) be the
continuous extension of that embedding, and put
\(\iota=\iota_\ell^{-1}\circ f\). In particular \(\iota|_K=j\).
Project `HarrisCoefficientIntegers K ℓ` to \(\mathcal O_\lambda\),
and read the level cohomology and Frobenius through this coefficient
factor. The compatible reductions on the smooth proper model
give the lisse system to which smooth proper purity applies.
The PEL description of the stalks and the Weil theorem for abelian
varieties give pointwise weight \(w_\rho\), and smooth proper purity
gives weight \(i+w_\rho\) in degree \(i\). Smooth proper
specialization identifies the Frobenius on the closed fibre with
geometric Frobenius on the level cohomology. Here \(w_\rho\) is
the weight of `_hw` in `RightFrame.CMHarrisKottwitzTraceComparisonStatement`,
with the inversion of the central character built into the ordinary
right frame. See [Inv] §5, pp. 661–662, [Weil II] Corollaires 3.3.6
and 3.3.9, pp. 206–207, and the
[right-frame conventions](../../Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzStatement.md).

The \(E^i\) inherit the Weil weights \(i+w_\rho\). Let \((\theta_B,k_B)\)
be the embedding and exponent of the matching datum \(B\) in
step 1. Write \(P_B\) for the complex right-frame polynomial
formed at \(\theta_B\) with the normalized Satake parameter of
the ordinary spherical component used with \(B\).
The spherical trace theorem
`KottwitzLocal.sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf`
evaluates the trace of `B.fj` on that line as
\(\sum_{\alpha\in\operatorname{Roots}(P_B)}\alpha^{k_B}\), with roots counted
with multiplicity.

Let \(P_v\in K[X]\) be the monic degree-\(n\) right-frame polynomial
of \(\pi_{p_0}\) for \(\theta\) and its place \(v\), from
`RightFrame.IsClozelSimilitudeTransfer`. With the target datum
\((\theta,k)\) on that ordinary component the spherical trace is
the \(k\)-th root power sum of \(j(P_v)\). Matching the transported
count test directly uses \((\theta_{\mathrm{ref}},k_{\mathrm{ref}})\)
and the polynomial for that datum. In this convention the
comparison must account for the ordinary spherical parameter
and identify its \(k_{\mathrm{ref}}\)-th root power sum with the
\(k\)-th root power sum of \(j(P_v)\) for the generic trace at
\(v\). When \(k_{\mathrm{ref}}=k\), agreement for all \(k\)
amounts to equality of the two multisets of roots after transport.

Assume the comparison gives these \(P_v\) power sums for every
positive \(k\). With the normalization in step 1, the isolated
alternating trace is \((-1)^d He/N\) times each sum.
Use \(N\) copies of each \(E^i\) so that the alternating
characteristic rational function has an integral signed exponent.
Writing \(Q_{i,v}\) for the characteristic polynomial on
\((E^i)^{\oplus N}\), equality of all positive power traces gives

\[
 \prod_i Q_{i,v}(X)^{(-1)^i}=j(P_v)(X)^{(-1)^d H e}.
\]

The weight-separation argument of [Inv] §6, p. 664, applies to
this identity. Distinct cohomological degrees have distinct weights,
so different degrees cannot cancel one another's roots. The
degrees of parity opposite to \(d\) vanish, and the direct sum of
the surviving spaces has characteristic polynomial \(j(P_v)^{He}\)
in the complex realization.
The multiplicity is positive and independent of \(v\). The direct
sum is a continuous representation of rank \(He n\), cofinitely
unramified because the level cohomology is. Clozel's local transfer
gives roots \(q_v^{(n-1)/2}\mu_v(\varpi_v)t_j\) for Satake
parameters \(t_j\) and an algebraic Hecke character \(\mu\). The
normalization over \(\overline{\mathbf Q}_\ell\) twists by the
inverse of the avatar of \(\mu\), giving the arithmetic Euler
polynomials with the same multiplicity. The automorphic occurrence
supplies the finite part to which the construction applies, and the
one-place division datum brings it to the geometric endpoint. See
[Cl] Théorème 5.3, p. 132, (5.30)–(5.31), p. 141, and CM §5.3,
pp. 142–144.

## Lean interfaces and inputs

The table records the Library at commit
`86010b864aa7eacd0667233134fcefc3b22a0876`. The interface column
gives the names and modules for the route. An interface marked
*absent* has no declaration at that commit. *Statement* marks a
published proposition, and *proved* identifies a theorem or
construction at that commit.

`RightFrame` abbreviates `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`,
`KottwitzLocal`, `KottwitzReal` and `KottwitzGlobal` are under
`Langlands.Shimura`, and `KottwitzPointCount` is under
`Langlands.Shimura.PEL`. Names grouped after a qualified name in
one module share its namespace. Module paths beginning with `PEL/` or
`Unitary/` are relative to `Langlands/Shimura/`. Those beginning
with `RightFrame/` are relative to `Langlands/Shimura/PEL/`.

| Step | Interface and module | Published declarations met | Inputs and state at the recorded commit |
| --- | --- | --- | --- |
| 1, place and support | `KottwitzLocal.IsRegularAtPlace`, `RegularStableOrbitalMatchingIdentity`, `ChartRegularStableOrbitalMatching`, `RegularStableOrbitalMatchingOn`, `RegularStableOrbitalMatchingOnSplitStatement`, `RegularAtPlaceRationalStatement` in `Unitary/KottwitzRegularStableMatching.lean`. `RightFrame.HasRegularSupportAt` in `RightFrame/HarrisTaylorCMKottwitzRegularSupport.lean`. | `KottwitzLocal.StableOrbitalMatchingOn` (`Unitary/KottwitzChartStableMatching.lean`). | The regular interfaces are absent. `KottwitzLocal.splitChartRegularStableOrbitalMatching` is proved in `Unitary/KottwitzSplitChartRegularIdentity.lean`. |
| 1, all charts | `KottwitzLocal.RegularSimilitudeSphericalFundamentalLemma`, `RegularSimilitudeUnitFundamentalLemma`, `RegularStableOrbitalMatchingOnAllStatement`, `RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz` in `Unitary/KottwitzRegularSphericalFundamentalLemma.lean`. | `KottwitzLocal.SimilitudeSphericalFundamentalLemma` in `Unitary/KottwitzSphericalFundamentalLemma.lean` (statement). | Regular spherical matching on all charts is absent. Its split branch has the proved split-chart identity. |
| 1, real tests | `KottwitzReal.HarrisKottwitzRegularRealTestsStatement`, `HarrisKottwitzRegularRealInputsReductionStatement`, `RegularCentreProjectionStatement` in `PEL/HarrisKottwitzRegularRealTests.lean`. | `KottwitzReal.HarrisKottwitzRealTestsStatement` (`PEL/HarrisKottwitzRealTests.lean`) and `HasRegularStableOrbitalValues`, `HarrisRegularPseudoCoefficientStableOrbitalStatement` (`PEL/HarrisPseudoCoefficientStableOrbitalReduction.lean`). | The regular tests and centre projection interfaces are absent. The regular pseudo-coefficient orbital formula is available as a statement. `KottwitzReal.exists_centrallyCovariant_with_stableOrbitalValues_and_traces` (`RightFrame/HarrisTaylorCMKottwitzCentreProjection.lean`) proves the projection under the published stable-value hypotheses. |
| 1, regular count and regrouping | `KottwitzPointCount.IsRegularRational`, `HasRegularAwaySupportAt`, `HasRegularFiniteSupportAt` in `PEL/HarrisKottwitzRegularTriples.lean`, `KottwitzPointCount.HarrisKottwitzRegularPointCountStatement` in `PEL/HarrisKottwitzRegularPointCount.lean`, `KottwitzGlobal.HarrisKottwitzRegularGeometricSideStatement`, `RegularAdelicClassesMetStatement` in `PEL/HarrisKottwitzRegularGeometricSide.lean`, and `KottwitzLocal.CommutativeCentralizerSignStatement` in `Unitary/KottwitzRegularCentralizerSign.lean`. | `KottwitzPointCount.HarrisKottwitzPointCountStatement` (`PEL/HarrisKottwitzPointCount.lean`) and `KottwitzGlobal.HarrisKottwitzLemma41Statement` (`PEL/HarrisKottwitzLemma41.lean`) are statements. | The regular covolume interfaces are absent. `Langlands.CentralSimple.NumberFieldUnitaryConjugateRepresentativesStatement` (`Langlands/Algebra/CentralSimple/NumberFieldUnitaryConjugateRepresentativesStatement.lean`) is proved by `numberFieldUnitaryConjugateRepresentatives` in the companion `NumberFieldUnitaryConjugateRepresentativesProof.lean`. The equivalence `Langlands.GroupScheme.adelicallyConjugateClassesEquivRelativeHasseKernel` is constructed in `PEL/HarrisKottwitzAdelicConjugateClasses.lean`. |
| 1, comparison of Frobenius tests | `RightFrame.CMHarrisKottwitzRegularCountTestComparisonStatement` in `Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzRegularCountTestComparison.lean`. | `KottwitzPointCount.harrisPlace_conjugatedBase` and `harrisReflexExtensionDegree` (`PEL/HarrisKottwitzPointCountGeometry.lean`). `Langlands.Shimura.KottwitzDual.localDegree_eq_inertiaDegree_harrisCM` (`Unitary/KottwitzFrameHarrisCMComparison.lean`). | The full weighted regular-sum comparison in (g) is absent. The place and degree identities are proved inputs for the Frobenius conventions. |
| 1, Lefschetz comparison | `RightFrame.CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement`, `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement` in `RightFrame/HarrisTaylorCMKottwitzRegularLefschetz.lean`. | `RightFrame.CMHarrisKottwitzLefschetzGeometricSideStatement` and `CMHarrisKottwitzSpectralSideStatement` (`RightFrame/HarrisTaylorCMKottwitzTraceSides.lean`). `CMHarrisKottwitzAutomorphicCohomologyTraceStatement` (`RightFrame/HarrisTaylorCMKottwitzCohomologyTrace.lean`). | The regular Lefschetz comparisons are absent. `Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz.FrobeniusCorrespondenceLefschetzStatement` (`Langlands/Geometry/EtaleFrobeniusCorrespondenceLefschetz.lean`) is a statement. Its input comparing the \(\lambda\)-adic cohomology of a lisse reduction system with its pro-étale realization is absent. The comparison also uses integral models at almost all primes, the regular covolume count and the weighted count-test comparison in (g). See the [geometric-side inputs](kottwitz-lefschetz-geometric-side-inputs.md) for the general setup. |
| 2, regular powers and simple factors | `Langlands.Jacquet.SphericalCompressionNonNilpotentStatement` in `Langlands/Representation/Jacquet/SphericalCompressionNonNilpotent.lean`. `Langlands.LinearAlgebra.SimpleTensorModuleCharacterStatement` in `Langlands/LinearAlgebra/SimpleTensorModuleCharacter.lean`. | `Langlands.BaseChange.regularElementaryTest` (`Langlands/BaseChange/RegularElementaryTests.lean`). | Both interfaces are absent. The larger-coset support identity `Langlands.BaseChange.regularElementary_doubleCoset_eq_twistedDiagonalSaturation` (`Langlands/BaseChange/RegularElementaryDoubleCoset.lean`), `Langlands.Jacquet.diagonalIwahoriContraction` (`Langlands/Representation/Jacquet/DiagonalIwahoriContraction.lean`), `Langlands.Jacquet.compressionMap_mul_of_factor` (`Langlands/BushnellKutzko/TypeJacquetCompression.lean`) and `Langlands.Jacquet.compressionJacquetLocalizationEquiv` (`Langlands/Representation/Jacquet/CompressionLocalization.lean`) are proved inputs. |
| 2, isolation at the refined level | `RightFrame.CMHarrisRegularSupportAutomorphicIsolationStatement` in `RightFrame/HarrisTaylorCMKottwitzRegularIsolation.lean`. | `RightFrame.IsClozelSimilitudeTransfer` and `ClozelMiddleDegreeOccurrenceStatement` in `RightFrame/HarrisClozelSimilitudeTransferStatement.lean`. | Regular-support isolation is absent. `cmHarrisAutomorphicMatsushimaHecke` (`PEL/HarrisCMAutomorphicMatsushimaHeckeProof.lean`), `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.finite_cmHarrisAutomorphicCharacterLevelCohomology` (`RightFrame/HarrisTaylorCMKottwitzLevelCohomologyFinite.lean`), and the full-algebra density result `isolatingLevelHeckeElement` (`Langlands/Shimura/LevelHeckeIsolatingElement.lean`) are proved. |
| 3, powers and cofinite trace comparison | `Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement` in `Langlands/LinearAlgebra/IsolatedTrace.lean`. `LevelHeckeCombinationLinearStatement` and `LevelHeckeActionMultiplicativeStatement`, namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`, in `PEL/HarrisTaylorCMKottwitzHeckeCombinationLinear.lean`. | `RightFrame.HarrisMiddleDegreeGoodPrimesStatement` in `RightFrame/HarrisMiddleDegreeGaloisStatement.lean`. | The bounded trace and Hecke compatibility interfaces are absent. `RightFrame.harrisMiddleDegreeGoodPrimes` is proved in `RightFrame/HarrisMiddleDegreeGoodPrimesProof.lean`. Step 1 supplies the single-coset trace comparisons. |
| 4, local coefficients and specialization | `RightFrame.CMHarrisCoefficientPointwisePurityStatement`, `CMHarrisCoefficientLambdaReductionStatement`, `CMHarrisLevelFrobeniusSpecializationStatement` in `RightFrame/HarrisTaylorCMKottwitzCoefficientPurity.lean`. `Langlands.AbelianVariety.AbelianVarietyFrobeniusWeilStatement` in `Langlands/AbelianVariety/FiniteField/FrobeniusWeilStatement.lean`. | The coefficient tower and its local specialization. | The four interfaces are absent. `exists_cmHarrisCoefficientModel` in `PEL/HarrisKottwitzCoefficientModel.lean`, `cmHarrisLambdaSpecializationIso_geometricFrobenius` in `PEL/HarrisKottwitzAdicSpecialization.lean`, and `cmHarrisLambdaTowerAdmissibleContinuous` in `PEL/HarrisTaylorCMLambdaAdmissibleProof.lean` are proved. |
| 4, level purity and separation | `RightFrame.CMHarrisLambdaLevelFrobeniusPurityStatement` in `RightFrame/HarrisTaylorCMKottwitzRegularIsolation.lean`. `Langlands.Geometry.EtaleSmoothProperPurity.SmoothProperLisseSystemPurityStatement`, `ConstantSystemPurityStatement`, `IsPointwisePure`, `frobeniusOperator` in `Langlands/Geometry/EtaleSmoothProperPurity.lean`. | `RightFrame.CMHarrisKottwitzTraceComparisonStatement` and its `_hw` convention (`RightFrame/HarrisTaylorCMKottwitzTraceComparison.lean`). | Level and smooth proper purity interfaces are absent. `KottwitzLocal.sphericalHeckeTrace_eq_rootPowerSum_framePolynomialOf` (`Unitary/KottwitzSphericalTraceParameter.lean`) is proved for the embedding and exponent of the matching datum. `Langlands.Cohomology.Weights.WeightSeparationStatement` (`Langlands/Cohomology/Weights/Separation.lean`) is proved by `weightSeparationStatement` in the companion `SeparationProof.lean`. |
| 4, Galois reduction and arithmetic normalization | `RightFrame.HarrisCohomologicalTransferGaloisReductionStatement`, `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement`, `CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement`, `CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement`, `HarrisKottwitzRegularRealTestsEveryDatumStatement` in `RightFrame/HarrisCohomologicalTransferGaloisReductionStatement.lean`. `Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement` in `Langlands/Galois/HarrisAlgebraicClosureNormalizationStatement.lean`. | `RightFrame.DivisionCMRepresentabilityEveryDatumStatement` (`RightFrame/HarrisEvenGeometricMultiplicityAssemblyStatement.lean`), `RightFrame.HarrisMiddleDegreeGaloisReductionStatement` (`RightFrame/HarrisMiddleDegreeGaloisReductionStatement.lean`) and `Langlands.GaloisRepresentation.HarrisMiddleDegreeNormalizationStatement` (`Langlands/Galois/HarrisMiddleDegreeNormalizationStatement.lean`). | The new reduction and the normalization over the algebraic closure are absent. The reduction takes representability, regular trace comparison, level purity, automorphic isolation, regular real tests, all-chart regular matching, bounded isolated traces, and normalization over the algebraic closure as premises. |
| Endpoint | `RightFrame.HarrisCohomologicalTransferGaloisStatement`, `ClozelAutomorphicOccurrenceStatement`, `HarrisCohomologicalTransferGaloisEveryDatumStatement`, `ClozelAutomorphicOccurrenceEveryDatumStatement`, `HarrisEvenGeometricMultiplicityPurityAssemblyStatement` in `RightFrame/HarrisCohomologicalTransferGaloisStatement.lean`. | `RightFrame.HarrisEvenGeometricMultiplicityUniverseZeroStatement` and `HarrisEvenGeometricMultiplicityAssemblyStatement` in `RightFrame/HarrisEvenGeometricMultiplicityAssemblyStatement.lean`. | The new interfaces are absent. `Langlands.Shimura.FiniteUnitary.HarrisEvenOnePlaceDatumStatement` (`Unitary/HarrisEvenOnePlaceDatumStatement.lean`) is proved by `harrisEvenOnePlaceDatum` (`Unitary/HarrisEvenOnePlaceDatum.lean`). `Langlands.GaloisRepresentation.harris1998Multiplicity_of_evenGeometric` (`Langlands/Galois/HarrisEvenGeometricMultiplicityStatement.lean`) gives the conditional passage to Harris's theorem. |

## Sources

- **[Inv]** R. E. Kottwitz, *On the λ-adic representations associated to
  some simple Shimura varieties*, Invent. Math. 108 (1992), 653–665
  (`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`).
  §1, pp. 655–658, gives the automorphic input. §2, Lemma 2, p. 658, gives the
  obstruction calculation. §§3–4, pp. 658–661, give the real and
  trace-formula inputs. §5, pp. 661–664, gives the Frobenius
  calculation, and §6, p. 664, separates the weights.
- **[JAMS]** R. E. Kottwitz, *Points on some Shimura varieties over
  finite fields*, J. Amer. Math. Soc. 5 (1992), 373–444
  (`kottwitz-1992-points-shimura-finite-fields`, SHA-256
  `c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`).
  §16, pp. 430–433, and §19, (19.2)–(19.6), pp. 440–442.
- **[Lab]** J.-P. Labesse, *Fonctions élémentaires et lemme fondamental
  pour le changement de base stable*, Duke Math. J. 61 (1990), 519–530
  (`labesse-1990-fonctions-elementaires`, SHA-256
  `ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`).
  §2, pp. 520–522, describes the elementary tests and their orbital integrals.
- **[Cas]** W. Casselman, *Introduction to the theory of admissible
  representations of p-adic reductive groups*, 1995 draft
  (`casselman-1995-admissible-representations`, SHA-256
  `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`).
  Theorem 3.3.1, p. 35, and Proposition 4.1.4, pp. 38–39, give the Jacquet-module
  and compression inputs. Lemmas 4.1.5 and 4.1.7, p. 39, give the
  double-coset product and its compression action.
- **[Weil II]** P. Deligne, *La conjecture de Weil. II*,
  Publ. Math. IHÉS 52 (1980), 137–252 (`deligne-1980-weil-ii`, SHA-256
  `99d3c62a83fd9fb41af17d165e4a63d7120a7edf3c5c4a409fa50f2e64b1cd20`).
  Corollaires 3.3.6 and 3.3.9, pp. 206–207. For the abelian-variety
  input see D. Mumford, *Abelian Varieties*, 2nd ed. (1974)
  (`mumford-1974-abelian-varieties-2nd-ed`, SHA-256
  `5ed7f41883ecdf8304c5e9f6543bf22614150502575ebbe1d413c9fd2ceddeb6`), §21, pp. 203–206.
- **[Cl]** L. Clozel, *Représentations galoisiennes associées aux
  représentations automorphes autoduales de GL(n)*,
  Publ. Math. IHÉS 73 (1991), 97–145 (`clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`).
  Théorème 5.3, p. 132, the local calculation (5.30)–(5.31), p. 141,
  and CM §5.3, pp. 142–144, including Théorème 5.7, p. 142.
- **[H]** M. Harris, *The local Langlands conjecture for* \(GL(n)\)
  *over a* \(p\)*-adic field,* \(n<p\), Invent. Math. 134 (1998),
  177–210 (`harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`).
  Theorem 1.2, p. 185.
