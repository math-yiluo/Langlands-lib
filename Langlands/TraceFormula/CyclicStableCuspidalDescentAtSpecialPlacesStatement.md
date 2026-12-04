# Descent of a stable cuspidal class with two special supercuspidal places

The module `Langlands.TraceFormula.CyclicStableCuspidalDescentAtSpecialPlacesStatement` defines
the proposition `CyclicStableCuspidalDescentAtSpecialPlacesStatement` and does not prove it. Its
universe parameters are `u uV uW`: `K` and `L` live in `u`, `uV` is the universe of the spectral
presentations over `K` and `uW` that of the spectral presentations over `L` (in
`IsoClass.HasSupercuspidalComponent.{u, uW}` and `IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}`).

It is the descent statement of the package described on the page of
`Langlands.TraceFormula.CyclicSpecialPlace`.

## The statement

The fields `K L : Type u`, `σ`, `l` with `IsCyclicAlgebra σ l`, and the hypothesis that every
infinite place of `K` is cyclic-shift split are as in
`CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement`. No character `η` occurs. Further:

- `T` is a cuspidal operator realization of `GL_{r+1}` over `L` with unitary central character,
  whose class is stable under `σ` (`T.isoClass.IsGaloisStable σ`);
- `v₁ ≠ v₂` are finite places of `K` with `IsCyclicSpecialPlace σ l v₁` and
  `IsCyclicSpecialPlace σ l v₂`;
- for every place `w` of `L` above `v₁`, and for every place `w` above `v₂`,
  `IsoClass.HasSupercuspidalComponent T.isoClass w.1`.

**Conclusion.** There is a cuspidal operator realization `S` of `GL_{r+1}` over `K` with unitary
central character such that `IsoClass.IsWeakBaseChangeOf T.isoClass S.isoClass`, and, for
`i = 1, 2`, if `IsCyclicShiftSplit K L (vᵢ.adicCompletion K) σ l` then
`IsoClass.HasSupercuspidalComponent S.isoClass vᵢ`.

**The supercuspidality clauses are restricted to split special places.** In degree `l = 1` the
descent is an arithmetic pullback and every component is transported (first part of the argument
below). For `l ≥ 2`, in the comparison below one special place `u` carries matching cusp forms
(test functions with vanishing constant terms) on both sides, and the other one, `u'`, carries
test functions supported on the elliptic set. A nonzero trace on a cusp form forces a
supercuspidal component at the place carrying it: an
irreducible admissible representation that is not supercuspidal embeds in a representation
induced from a proper parabolic subgroup (Bernstein–Zelevinsky 1977, §§2.3–2.5, printed
pp. 446–447), and a function whose unipotent averages vanish (`HasVanishingConstantTerms`, module
`Langlands.BaseChange.CuspForm`) acts by zero on such an induced representation, hence on its
subquotients. So the argument shows that the descended class is supercuspidal at the place
carrying the cusp forms. A place that carries only elliptic support gives no such detection; the
conclusion there would need a separate local argument, which the Library does not contain.

A cyclic-shift split special place can always carry the cusp forms: the Library constructs the
matching split pairs (step 1). The comparison is then run once for each split special place,
with that place carrying the cusp forms, and the fibre theorem moves both conclusions to one
descent (step 7). A non-split special place could carry them only through
`TwistedSupercuspidalCuspFormMatchingStatement`, which the Library states without proof; the
statement does not record supercuspidality there. With that matching statement, the same
argument, run with `u` the non-split place, would give it.

## Instances and related statements

- **Both special places non-split, prime degree, without the supercuspidality clauses.** This is
  `CyclicStableCuspidalDescentAtNonsplitPlacesStatement` (module
  `Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesStatement`). Its hypothesis
  `IsUnramifiedAtInfinitePlaces` agrees with the cyclic-shift splitting of the infinite places in
  prime degree (`unramifiedInfiniteCyclicSplit`, module
  `Langlands.TraceFormula.UnramifiedInfiniteCyclicSplit`, gives one direction). It asks for one
  presentation with supercuspidal components at both places; two presentations with irreducible
  components there have isomorphic components (`localComponent_isoClass_eq`). The Library reduces
  it to the matching of cusp forms `TwistedSupercuspidalCuspFormMatchingStatement` by the proved
  `cyclicStableCuspidalDescentAtNonsplitPlacesReduction` (module
  `Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesProof`).
  `RestrictedCyclicStableDescentStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement`) is its case over CM
  fields at a conjugate pair.
- **Both special places split, any degree.** The existence of `S` is a consequence of the proved
  `cyclicStableCuspidalDescentTraceIdentity` (statement
  `CyclicStableCuspidalDescentTraceIdentityStatement`, module
  `Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityProof`), applied with an
  auxiliary finite place `v` with a single place above it and a presentation of `T` with
  supercuspidal components above `v₁, v₂` and an irreducible admissible component above `v`
  (`exists_presentation_irreducible_admissible` with `localComponent_isoClass_eq`). Every place
  qualifies when `l = 1`. When `l ≥ 2`, Chebotarev's theorem in the proved form
  `chebotarevPrimeRealizationStatement` (module
  `Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof`), applied to the generator `σ`
  (Galois by `IsCyclicAlgebra.isGalois_and_zpowers`), gives a prime of `K` outside any finite set
  with an unramified prime above it at which `σ` is a Frobenius; since `σ` generates the Galois
  group, it is the only prime above it (the module
  `Langlands.TraceFormula.CyclicFieldGlobalizationProof` proves that the extended ideal is then
  prime). The Library has no theorem that states the existence of such a place in the form
  `∀ w' : FinitePlacesAbove L v, w' = w`; this translation is the one step of the existence of
  `S` in this case that is not formalized. The supercuspidality clauses need more (configuration
  (C) below).
- `RestrictedCyclicWeakBaseChangeSupercuspidalStatement` asks for supercuspidality of the lower
  class at a non-split place. It does not follow from this statement, whose supercuspidality
  clauses concern split places only. It would follow from the unrestricted clause together with
  the fibre statement `CyclicStableCuspidalDescentFibreAtSpecialPlacesStatement`, since a twist by
  a character of finite order keeps a component supercuspidal; its own page describes the route of
  its proof.

This module contains none of these implications.

## How the statement can be proved

The argument is not formalized in this module. Notation: `n = r + 1`, `L_x = K_x ⊗_K L`,
`σ_x = id ⊗ σ`, `N_x` the image of the local norm `L_xˣ → K_xˣ`.

### Degree one

Let `l = 1`. Then `Module.finrank K L = 1` (`IsCyclicAlgebra`), so `algebraMap K L` is a ring
isomorphism `e : K ≃+* L`. Every finite place `v` of `K` has a place above it
(the instance `finitePlacesAbove_nonempty`), and every place `w` above `v` equals `finitePlaceEquiv e.symm v`
(`degreeOne_placeAbove_eq`, module `Langlands.Automorphic.DegreeOneCuspidalDescent`). Take for
`S` the arithmetic pullback `T.arithmeticComap e`. This is the realization built in the proof of
`degreeOne_cuspidalDescent` (same module), and one pullback serves both special places:

- `S` has unitary central character (`arithmeticComapUnitaryCentralCharacter`);
- the class of `T` is a weak base change of the class of `S`
  (`isWeakBaseChangeOf_arithmeticComap_of_finrank_eq_one`, module
  `Langlands.Automorphic.Unramified.CyclicStableDescentReductionProof`, applied with
  `cuspidalSpectralAttachmentExistence` and `cuspidalSpectralArithmeticComap` as in the proof
  of `degreeOne_cuspidalDescent`);
- for `i = 1, 2` let `wᵢ` be the place above `vᵢ`. The class of `T` has a supercuspidal component
  at `wᵢ` by hypothesis, so `arithmeticComapSupercuspidalComponent` (module
  `Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof`) gives a supercuspidal
  component of the class of `S` at `finitePlaceEquiv e wᵢ = vᵢ`. That theorem keeps the
  presentation universe `uW` of the hypothesis, while the conclusion asks for `uV`.
  `hasSupercuspidalComponent_iff` gives a presentation of `S` in `uW` with that component, and
  `exists_presentation_irreducible_admissible` gives one in `uV` with irreducible components.
  `localComponent_isoClass_eq` compares their components at `vᵢ`; its two presentations may live
  in different universes. `IsSupercuspidal.of_isoClass_eq` then gives the component in `uV`.

`degreeOne_localComponent_equiv` describes the components of this pullback. Take a presentation
of `S` whose component at `vᵢ` is irreducible, and a presentation of `T` whose component at `wᵢ`
is irreducible. Then the first component is equivalent to the second pulled back along a
topological group isomorphism `GL_n(K_{vᵢ}) ≃ GL_n(L_{wᵢ})`. That isomorphism agrees with the base
change map followed by the `wᵢ`-component of `finiteTensorMap vᵢ`.
`arithmeticComap_localComponent_isSupercuspidal` transports supercuspidality along this pullback.
In degree one every ingredient is proved; the Library has no theorem stating the assembly. The
comparison below is not used: its spherical comparison needs `2 ≤ l`.

### Degree at least two

Let `l ≥ 2`. The argument compares the simple twisted trace formula over `L` with the simple
trace formula over `K`, as in Arthur–Clozel, Chapter 1, §6.3 (printed pp. 54–57). Its global
steps are those of two proved theorems: `cyclicStableCuspidalDescentAtNonsplitPlacesReduction`
(module `Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesProof`) and
`cyclicStableCuspidalSpectralComparison` (module
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof`). They vary the test
functions at one finite place `b` with a single place `w_b` above it. One special place `u`
carries matching cusp forms. The other one, `u'`, either is `b` or carries a fixed elliptic pair.
There are three configurations:

- **(A)** both special places non-split: `u = v₁`, `b = u' = v₂`, elliptic family at `b`;
- **(B)** one special place split and one not: `u` the split one, `b = u'` the non-split one,
  elliptic family at `b`;
- **(C)** both special places split: `u = vᵢ` and `u'` the other one, carrying an elliptic pair;
  `b` an auxiliary finite place with a single place above it (instance list above), carrying the
  regular family.

0. **Normalization.** `cuspidalGaloisStableSplitCentreTwist` (module
   `Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport`) gives `t` such that
   `U = T ⊗ (‖·‖_L^{it} ∘ det)` is trivial on the split centre and `σ`-stable. `normComp_normPower`
   identifies `‖·‖_L^{it}` with the norm pullback of `χ = ‖·‖_K^{it}`. Fix a presentation of `T`
   whose components are irreducible and admissible, supercuspidal at the places above `v₁` and
   `v₂` (`exists_presentation_irreducible_admissible` and `localComponent_isoClass_eq`). Its
   twist stays supercuspidal there (`heckeDeterminantTwistSupercuspidal`).

1. **Cusp forms at `u`.**
   - *`u` split.* The components of `U` above `u`, transported to `K_u`, are supercuspidal and
     isomorphic to one another by `σ`-stability. `splitPlaceCyclicTestPairs` (module
     `Langlands.TraceFormula.SplitPlaceCyclicTestPairs`, first branch, through
     `splitPlaceNormalizedAuxiliary` and the proved `splitTensorTwistedTrace`) gives a concordant
     pair `(f_u, φ_u)` of cusp forms on `GL_n(K_u)` and on `GL_n(L_u)` whose upper twisted trace
     does not vanish. `cyclicScalarUpperGroupedPresentationFactor` identifies that trace with
     the upper local factor of the comparison.
   - *`u` non-split (configuration A).* Then `l` is prime and the component `U_w` at the place
     `w` above `u` is a `σ`-stable supercuspidal representation.
     `TwistedSupercuspidalCuspFormMatchingStatement` gives concordant cusp forms with nonzero
     twisted trace. The Library states it without proof and derives it from
     `SigmaStableSupercuspidalDescentStatement`, also stated without proof, and the proved
     `supercuspidalCoefficientEllipticMatching`.

2. **The family at `b`.**
   - *Elliptic family (A, B).* Pairs `(φ, f)` with `φ` supported in the `σ_b`-elliptic set and
     `f` concordant with it, supported in the regular elliptic set with determinants in `N_b`.
     Here `U_{w_b}` is supercuspidal by hypothesis.
   - *Regular family (C).* The pairs `RegularNormConcordantPair` (module
     `Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionStatement`): `φ` supported in the
     `σ_b`-regular set, `f` concordant with it, supported in the regular set with determinants in
     `N_b`. Here `U_{w_b}` is only irreducible and admissible. An elliptic family at `b` would
     need `U_{w_b}` supercuspidal for its nonvanishing, so it is not used in this configuration.

3. **Tests at the other places of the level.** `exists_cyclicScalarUpperRegularFiniteTest`
   (module `Langlands.TraceFormula.CyclicScalarPresentationFactors`, from the proved
   `twistedTraceRegularNonvanishing`) gives concordant regular tests with nonzero upper factor.
   The tests are assembled into a test choice `CyclicScalarPlaceTestChoice` at `b`:
   - (A): `cyclicScalarPlaceTestChoice_elliptic` (module
     `Langlands.TraceFormula.CyclicBaseChangeSplitCentreComparisonProducer`), through
     `cyclicScalarAuxiliaryTests` and `cyclicScalarAssembly_insert_elliptic`;
   - (B): the Library has no theorem stating this choice. It would be assembled as
     `cyclicScalarAuxiliaryTests` assembles its choice, with the split pair of step 1 in place of
     the matching of cusp forms, exactly as `cyclicScalarSplitAuxiliaryTests` uses it, and with
     the family inserted by `cyclicScalarAssembly_insert_elliptic`. This assembly is the one step
     of configuration (B) that is not formalized;
   - (C): `cyclicScalarSplitPlaceTestChoice` (module
     `Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice`) for the regular family. Its tests
     away from `b` come from `cyclicScalarSplitAuxiliaryTests`: a cusp-form pair at the first of
     the two split places (`HasVanishingConstantTerms` for its lower and upper tests) and an
     elliptic pair at the second. Order the two places so that `u = vᵢ` comes first; the
     hypotheses are symmetric.

4. **The comparison.** `cyclicScalarSphericalTraceComparisonDischarge` turns the test choice
   into the spherical comparison at `b`. It applies the simple trace formula and its twisted
   form through `generalLinearBaseChangeGlobalMatching`, `fundamentalLemma` and the Euler
   constituent recovery clause `cuspidalSpectralRigidity.2.2`. It needs `2 ≤ l` and
   `IsUnramifiedAtInfinitePlaces K L` (`cyclicShiftSplitUnramifiedAtInfinity`). Internally,
   `exists_cyclicScalarUpperArchimedeanTraceDetection` fixes the archimedean convolution and
   `cyclicScalarFactoredSpectralComparison` supplies the common scalar `c > 0`.
   `HasCuspidalSphericalTraceComparison.to_heckeComparison` and `cuspidalHeckeTraceAssembly`
   with the fibre theorem `cyclicCuspidalFiber` then give finitely many cuspidal classes `S_j`
   over `K`, each with unitary central character and with `U` as weak base change. For every
   pair `(φ, f)` of the family at `b`,

   `tr(U_{w_b}(φ) ∘ B) = Σ_j (c / a) · d_j · tr S_{j,b}(f)`,

   where `a ≠ 0` and `B` are fixed. In configuration (C) this is the conclusion of
   `cyclicStableCuspidalSpectralComparison`.

   **The coefficients.** In the proof of `cyclicScalarSphericalTraceComparisonFamily` (module
   `Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonFamily`), `d_j` is the lower away
   weight `cyclicScalarLowerAwayWeight` (module `Langlands.TraceFormula.CyclicScalarWeightsAtPlace`)
   of the `j`-th lower summand. It is the product of the summand's scale, its archimedean trace
   and its local traces on the fixed tests at the places of the level other than `b`. One of
   these factors is its trace at `u` on the lower cusp form `f_u`.
   `HasCuspidalSphericalTraceComparison.to_heckeComparison` passes `d_j` on unchanged to the
   classes of the fibre, and `cuspidalHeckeTraceAssembly` multiplies it by `c / a`. By
   `cyclicScalarLowerPresentationFactor`, the factor at `u` is `tr S_{j,u}(f_u)`, computed in a
   presentation of `S_j` that is irreducible at `u`. The statements of these theorems keep `d_j`
   abstract.

5. **Existence.** Take a pair at `b` with nonzero upper twisted trace:
   - elliptic family: `exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace`
     with `twistedSupercuspidalEllipticNonvanishing` gives `φ`, and `exists_isEllipticNormTestPair`
     gives its lower partner;
   - regular family: `twistedTraceRegularNonvanishing` gives `φ`, and
     `exists_regular_norm_concordant` (module `Langlands.BaseChange.RegularNormTraceIdentity`)
     gives its lower partner.

   The sum in step 4 is then not zero, so some term is not zero; in particular the family `S_j`
   is not empty. Untwisting, `S = S_j ⊗ (χ⁻¹ ∘ det)` has unitary central character
   (`hasUnitaryCentralCharacter_heckeDeterminantTwist`) and `T` as weak base change
   (`heckeDeterminantTwist_isWeakBaseChangeOf`, `normComp_inv`,
   `heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal`). In configuration (C),
   `cyclicStableCuspidalDescentTraceIdentity` gives this existence directly.

6. **Supercuspidality at the split special place `u`.** Choose in step 5 an index `j` whose term
   is not zero. Then `d_j ≠ 0`, so by step 4 `tr S_{j,u}(f_u) ≠ 0`. A nonzero trace on a cusp form
   forces a supercuspidal component (Bernstein–Zelevinsky, recalled above), so `S_j` has a
   supercuspidal component at `u`. Twisting by `χ⁻¹ ∘ det` keeps it supercuspidal
   (`heckeDeterminantTwistSupercuspidal`), so `S` has a supercuspidal component at `u`. In
   configuration (B) this is the clause at the split special place.

7. **Both clauses in configuration (C).** Run steps 0–6 twice. With `u = v₁` they give `S⁽¹⁾`,
   supercuspidal at `v₁`; with `u = v₂` they give `S⁽²⁾`, supercuspidal at `v₂`. Both have `T` as
   weak base change. As in the proof of `weakBaseChangeFiberNormTraceReduction` (module
   `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction`), `cyclicCuspidalFiber`
   with `CyclicCuspidalFiberStatement.of_common_weakBaseChange` gives a Hecke character `ψ` of
   finite order, trivial on norms, with `IsFiniteOrderDeterminantTwist ψ` relating the classes of
   `S⁽²⁾` and `S⁽¹⁾`. By `CuspidalOperatorRealization.IsoClass.isFiniteOrderDeterminantTwist_iff_eq`
   (module
   `Langlands.Automorphic.OperatorDeterminantTwistClasses`), the class of `S⁽¹⁾` is the
   determinant twist by `ψ` of the class of `S⁽²⁾`. A presentation of `S⁽²⁾` with a supercuspidal
   component at `v₂` twists to a presentation of that twist whose component at `v₂` is still
   supercuspidal (`CuspidalSpectralPresentation.determinantTwist_localComponent_isSupercuspidal`,
   module `Langlands.Global.Arithmetic.HarrisFiniteCharacterCorrectionProof`). So `S = S⁽¹⁾` has
   supercuspidal components at `v₁` and at `v₂`.

**What the argument uses.** In degree one, only proved theorems of the Library. In degree at
least two the global comparison (steps 0, 2, 4, 5) is carried by proved theorems named above.
The inputs that the Library does not contain are:

- configuration (A): `TwistedSupercuspidalCuspFormMatchingStatement` (through
  `SigmaStableSupercuspidalDescentStatement`), stated without proof. This is the case
  `CyclicStableCuspidalDescentAtNonsplitPlacesStatement`, whose reduction is proved;
- configuration (B): the assembly of the test choice in step 3;
- configuration (C): the translation of Chebotarev's theorem into a place with a single place
  above it (instance list above);
- for the supercuspidality clauses (B, C):
  - the detection of supercuspidality by a nonzero trace on a cusp form (Bernstein–Zelevinsky
    1977, §§2.3–2.5), which is not in the Library;
  - a form of steps 3–4 that records what the proofs establish and the statements omit: the
    cusp-form property of the test at `u` chosen inside `cyclicScalarSplitPlaceTestChoice`, and
    the lower coefficients `d_j` as the away weights containing the factor at `u`.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), registered as
`arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`; PDF page = printed page
+ 14): Chapter 1, Lemmas 2.4–2.5, printed pp. 13–14, Lemma 2.12, printed p. 19, and §6.3,
printed pp. 54–57; Chapter III, Theorem 3.1, printed p. 201, and Theorem 4.2(d), printed
p. 202, with its proof, printed pp. 206–207.

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`; PDF page = printed page
+ 8): I.2.5, printed pp. 17–18; II.2.8, printed p. 68; II.6.3–II.6.7, printed pp. 119–124.

I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
Ann. Sci. ENS (4) 10 (1977), 441–472, registered as `bernstein-zelevinsky-1977-induced-i`:
§§2.3–2.5, printed pp. 446–447 (parabolic induction and Jacquet functors; an irreducible
representation that is not supercuspidal embeds in a properly induced one).

The statement is derived. It is the existence clause of Arthur–Clozel, Theorem III.4.2(d), and of
its arbitrary-degree analogue (Lemma III.6.3), for `σ`-stable cuspidal classes with
supercuspidal components above two special places, with supercuspidality of the descent at the
split special places. Neither source states it in this form.
