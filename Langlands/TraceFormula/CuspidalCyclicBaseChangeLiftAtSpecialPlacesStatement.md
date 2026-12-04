# Cyclic base change of a cuspidal class with two special supercuspidal places

The module `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement`
defines the proposition `CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement` and does not
prove it. Its universe parameters are `u uV uW`: `K` and `L` live in `u`, `uV` is the universe
of the spectral presentations over `K` and `uW` that of the spectral presentations over `L`
(through `IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}`).

It is the existence statement of the package described on the page of
`Langlands.TraceFormula.CyclicSpecialPlace`.

## The statement

**Fields.** `K L : Type u` are number fields with `[Algebra K L]` and compact additive adele
quotients. `σ : L ≃ₐ[K] L` and `l : ℕ` satisfy `IsCyclicAlgebra σ l` (module
`Langlands.BaseChange.Norm`): `L/K` is cyclic of degree `l` and `σ` generates its Galois group.
Every infinite place `u` of `K` satisfies `IsCyclicShiftSplit K L u.Completion σ l`: it splits
completely in `L`, with `σ` acting as the cyclic shift. Real places stay real.

**The character.** `η` is a Hecke character of `K` with `η.HasNormKernel L` (module
`Langlands.Global.HeckeCharacterNormKernel`).

**The class.** `S` is a cuspidal operator realization of `GL_{r+1}` over `K` with unitary
central character (`HasUnitaryCentralCharacter S`, module
`Langlands.Automorphic.AssociatedFactorStatement`).

**The places.** `v₁ ≠ v₂` are finite places of `K` with `IsCyclicSpecialPlace σ l v₁` and
`IsCyclicSpecialPlace σ l v₂`, such that

- `S.HasLiftableSupercuspidalComponent L η v₁`: `S` has a supercuspidal component `S_{v₁}` at
  `v₁`, not isomorphic to `S_{v₁} ⊗ (η_{v₁} ∘ det)` if `v₁` has a single place above it;
- `IsoClass.HasSupercuspidalComponent S.isoClass v₂`: `S` has a supercuspidal component at `v₂`.

**Conclusion.** There is a cuspidal operator realization `T` of `GL_{r+1}` over `L` with
`HasUnitaryCentralCharacter T`, `IsoClass.IsWeakBaseChangeOf T.isoClass S.isoClass` (module
`Langlands.Automorphic.Unramified.WeakTransfer`: at almost all places the Satake parameters of
`T` at `w` are those of `S` at the place below raised to the residue degree) and
`T.isoClass.IsGaloisStable σ` (module `Langlands.Automorphic.ArithmeticTransportRelation`).

The first special place carries matching cusp forms. The second carries only functions
supported on the regular elliptic set; it may be split or not, and its component may or may not
be isomorphic to its twist by `η`. In degree `l = 1` the hypothesis on `v₁` never holds (page of
`CyclicSpecialPlace`), so the statement is empty there.

## Instances and related statements

- **Both special places split, any degree `l ≥ 2`.** Then both components are liftable, and the
  statement has the content of the existence part (clauses 1 and 2) of
  `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` (module
  `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`), together with the
  `σ`-stability of the lift. That statement fixes a presentation `D` of `S` with irreducible
  admissible components; the `σ`-stability follows from the proved
  `cuspidalWeakBaseChangeGaloisStability`, as in step 5 below.
- **Prime degree, `v₁` split or `S_{v₁} ≇ S_{v₁} ⊗ η_{v₁}`.** This is the general form of the lift
  of which `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement`)
  is the case over CM fields at a conjugate pair `v, c(v)`, with `v₁` the place of the pair that
  is split or twist-unstable. That statement has two universes for the two fields; this one has
  one.
- The complementary case of two non-split places with twist-stable components is
  `RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement`; it is outside the reach of the
  simple trace formula (limit 2 on the page of `CyclicSpecialPlace`).

This module contains none of these implications.

## How the statement can be proved

The argument compares the simple trace formula of `GL_n` over `K` with the simple twisted
trace formula over `L`, as Arthur and Clozel do in Chapter 1, §6.3 (printed pp. 54–57) with two
split special places. It is not formalized in this module. Its global part is the proved
theorem `cyclicScalarLiftOfMatchedFiniteTests` (module
`Langlands.TraceFormula.CyclicScalarLiftFromLowerFibre`); what remains is the choice of finite
test functions at the special places. For each step the page names the Library results that
carry it and the statements that the Library states without proof.

**Notation.** `n = r + 1`. For a place `x` of `K` put `L_x = K_x ⊗_K L` and `σ_x = id ⊗ σ`.
Let `N_x ⊆ K_x^×` be the group of norms from `L_x^×`; it is `K_x^×` when `x` is split, and has
index `l` when `l` is prime and `x` has a single place above it (local class field theory).
Concordance of a function `φ_x` on `GL_n(L_x)` and `f_x` on `GL_n(K_x)` (`AreConcordant`, module
`Langlands.BaseChange.OrbitalIntegral`; Henniart–Lemaire I.2.5) means: the orbital integrals of
`f_x` vanish at the regular semisimple elements that are not norms, and at associated pairs the
`σ_x`-orbital integrals of `φ_x` equal those of `f_x`. Since `HasLiftableSupercuspidalComponent`
fails in degree one, assume `l ≥ 2`.

0. **Normalization.** `NormPowerTwist.exists_normPower_twist_isTrivialOnSplitCentre` (module
   `Langlands.Global.Factors.CuspidalNormPowerTwist`) gives a unitary character
   `χ = ‖·‖_K^{it}` such that `S' = S ⊗ (χ ∘ det)` is trivial on the split centre
   (`CuspidalPairPoles.IsTrivialOnSplitCentre`), as the simple trace formulas on
   `L²(A⁺ G(K) \ G(𝔸_K))` require; `weakBaseChangeSplitCentre` (module
   `Langlands.Automorphic.Unramified.WeakBaseChangeSplitCentre`) is the corresponding normalization
   of a pair. An unramified twist keeps local components supercuspidal
   (`heckeDeterminantTwistSupercuspidal`) and does not change the twist stabilizer at `v₁`, so
   the hypotheses pass to `S'`. A weak base change `T'` of `S'` gives the weak base change
   `T = T' ⊗ (χ⁻¹ ∘ N_{L/K} ∘ det)` of `S` (`heckeDeterminantTwist_isWeakBaseChangeOf`,
   `normComp_normPower`, `heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal`, as in the
   proof of `CyclicStableCuspidalSpectralComparisonSplitCentre`), with unitary central character
   (`hasUnitaryCentralCharacter_heckeDeterminantTwist`). Fix a presentation `P` of `S'` with
   irreducible admissible components at every finite place
   (`CuspidalOperatorRealization.exists_presentation_irreducible_admissible`, module
   `Langlands.Automorphic.DegreeOneCuspidalDescent`); by `localComponent_isoClass_eq` its
   components at `v₁` and `v₂` are supercuspidal, and the one at `v₁` is liftable.

1. **The global comparison.** `cyclicScalarLiftOfMatchedFiniteTests` takes `IsCyclicAlgebra σ l`,
   `2 ≤ l`, `IsUnramifiedAtInfinitePlaces K L` (from the cyclic-shift splitting of the infinite
   places by `cyclicShiftSplitUnramifiedAtInfinity`), the split-centre normalization of `S'`, the
   presentation `P`, and `HasCyclicScalarDetectingFiniteTests` for `s₀ = {v₁, v₂}`: for every
   finite set `t ⊇ s₀` and the normalized finite Haar measures (`finiteIntegralHaar`,
   `finiteWeilProductHaar`), a matched test array at level `t` (`CyclicMatchedFiniteTests`: a
   concordant pair at each place of `t`, cusp forms on both sides at one place, elliptic support
   at another) whose lower tests are supported on norm determinants and have nonzero trace
   against `P` at each place of `t`. It concludes with a cuspidal `T'` over `L` with unitary
   central character that is a weak base change of `S'`. Its proof carries the following steps.
   - *Archimedean tests.* `cyclicScalarLowerArchimedeanPositivity` chooses matched products of
     smooth convolutions at the infinite places (the lower test acts on every infinite factor as
     `(B^† B)^l`) whose lower trace is a nonnegative real number on every cuspidal summand and
     is nonzero on the summand of `S'`, so the lower side cannot cancel; no archimedean matching
     statement without proof is used.
   - *One constant for all levels.* `cyclicScalarFactoredSpectralComparisonAtLevel` fixes one
     choice of Haar measures and one constant `c > 0` such that, for every matched array at every
     level `t ⊇ s`, the twisted cuspidal sum is `c` times the ordinary one, each summand being
     the product of its archimedean factor and its local traces. It applies the simple trace
     formula and its twisted form through `generalLinearBaseChangeGlobalMatching` (the
     norm-one orbital integral identities) and `generalLinearBaseChangeBasePlaceTraceComparison`;
     the Hilbert–Schmidt inputs of the separate factors are
     `weilGeneralLinearTensorHilbertSchmidt` and `generalLinearTensorCuspidalHilbertSchmidt_of_pos`,
     and `uniformMatchedConvolutionAcrossLevels` with `exists_common_pos_trace_scalar` makes the
     constant independent of the level.
   - *Spherical variation and the fibre.* `cyclicScalarLiftFromLowerFibre`, through
     `cyclicScalarLowerFibreComparison`, varies the spherical tests outside the level with the
     same measures and the same `c` (`fundamentalLemma`), isolates the Hecke character of `S'`,
     and identifies the lower classes with that character as the twists of `S'` by characters
     trivial on norms (`cyclicCuspidalFiber`). The lower tests are supported on norm determinants,
     so these twists have the same trace; the lower side is a nonzero multiple of the trace of
     `S'`, and some `σ`-stable cuspidal summand on the upper side has the base-changed Hecke
     character.

   The archimedean and spherical components need no choice; the finite tests at the places of
   `t` are chosen in steps 2–4.

2. **Places of `t` other than `v₁, v₂`.** `cyclicPureFiniteNormTest` (module
   `Langlands.TraceFormula.CyclicPureFiniteNormTest`; any finite place, any Haar measures) gives
   a regularly supported test `f_x` with determinants in `N_x`, nonzero trace against the
   irreducible admissible component of `P`, and a concordant upper test that is a pure tensor
   over the places above `x`.

3. **Cusp forms at `v₁`.**
   - *`v₁` split.* `cyclicSplitFiniteAuxiliaryTests` (module
     `Langlands.TraceFormula.CyclicSplitFiniteTest`, first branch; built on
     `splitSupercuspidalAuxiliaryTests`) gives a cusp form `f_{v₁}` with `tr P_{v₁}(f_{v₁}) = 1` and
     split coordinates in which it is concordant with an upper cusp form; every test at a split
     place is supported on norm determinants (`cyclicNormSupported_of_split`).
   - *`v₁` not split.* Then `l` is prime, `v₁` has a single place `w₁` above it
     (`primeCyclicFinitePlaceDichotomy`) and `S_{v₁} ≇ S_{v₁} ⊗ η_{v₁}`. Let `Π_{w₁}` be a
     `σ`-lift of `S_{v₁}` (`IsSigmaLift`, Henniart–Lemaire II.2.7, printed p. 67), with
     intertwiner `A` and constant `c₁ ≠ 0`; it exists by `DiscreteSeriesSigmaLiftStatement`
     (Arthur–Clozel, Theorem I.6.2(a), printed p. 51), stated without proof. By
     `CuspidalSigmaLiftStructureStatement` (Henniart–Lemaire II.4.12, printed p. 96), `Π_{w₁}` is
     irreducible and supercuspidal; the Library proves that statement from four local statements
     (`cuspidalSigmaLiftStructure_from_selfPair`), two of which it proves, and states
     `DiscreteSeriesSigmaLiftStatement` and `SigmaLiftSelfPairLFactorStatement` without proof.
     `TwistedSupercuspidalCuspFormMatchingStatement` (for the local field `L_{w₁}`, any Haar
     measures) gives concordant cusp forms `φ`, `f` with `tr(Π_{w₁}(φ) ∘ A) ≠ 0`; the Library
     derives it from `SigmaStableSupercuspidalDescentStatement`, stated without proof, and the
     proved `supercuspidalCoefficientEllipticMatching`
     (`twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching`). Replace `f` by
     `f_{v₁} = f · (1_{N_{v₁}} ∘ det)`: `N_{v₁}` is open of finite index
     (`IsCyclicAlgebra.normRange_isOpen_finiteIndex`), so `1_{N_{v₁}} ∘ det` is locally constant
     and conjugation invariant; the unipotent averages of `f_{v₁}` are those of `f` times this
     factor, so they vanish; at regular semisimple norms the orbital integrals do not change and
     elsewhere they vanish, so `(φ, f_{v₁})` is concordant. By the lift identity,
     `tr S_{v₁}(f_{v₁}) = c₁⁻¹ tr(Π_{w₁}(φ) ∘ A) ≠ 0`. `uniquePlaceCyclicFiniteTestPair` (module
     `Langlands.TraceFormula.CyclicScalarUniquePlaceBridge`) turns the pair into a test pair at
     `v₁` for the normalized measures.

4. **Elliptic support at `v₂`.** Only the supercuspidality of `S_{v₂}` is used.
   - *`v₂` split.* `cyclicSplitFiniteAuxiliaryTests` (second branch) gives an elliptically
     supported `f_{v₂}` with nonzero trace and a concordant upper test.
   - *`v₂` not split.* `supercuspidalEllipticNormTest` (module
     `Langlands.BaseChange.SupercuspidalEllipticNormTest`; any Haar measures) gives `f_{v₂}`
     supported on regular elliptic elements with determinant in `N_{v₂}`, nonzero trace against
     `S_{v₂}`, and a concordant upper test supported on the `σ_{v₂}`-elliptic set;
     `uniquePlaceCyclicFiniteTestPair` turns it into a test pair at `v₂`.

   Whether `S_{v₂} ≅ S_{v₂} ⊗ η_{v₂}` plays no role.

   **Assembly.** With both special places split, `cyclicLiftMatchedFiniteTests` (module
   `Langlands.TraceFormula.CyclicLiftMatchedFiniteTests`) gives the arrays required in step 1
   directly. Otherwise `exists_matchedFiniteTests_of_localPairs` (module
   `Langlands.TraceFormula.MatchedFiniteTestInsertion`) assembles the local pairs of steps 2–4
   with cusp place `v₁` and elliptic place `v₂`, as `cyclicLiftMatchedFiniteTests` does with two
   split places; the Library has no theorem stating the choice for a non-split special place.

5. **Conclusion.** Step 1 gives `T'`, and step 0 gives `T` with unitary central character and
   `T` a weak base change of `S`. `T` is `σ`-stable by `cuspidalWeakBaseChangeGaloisStability`
   (module `Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeGaloisStability`) with the
   Euler constituent recovery clause `cuspidalSpectralRigidity.2.2`: the `σ`-conjugate of `T` is
   a weak base change of `S` as well, and two cuspidal classes with the same Satake parameters at
   almost all places coincide.

**What the argument uses.** The liftability of `S_{v₁}` is used in step 3 only, the
supercuspidality of `S_{v₂}` in step 4. The argument does not use that the twists by `η^j` are
distinct. With `v₁` split it uses only theorems that the Library proves, besides the assembly of
the local pairs when `v₂` is not split (step 4). With `v₁` not split it uses in addition three
local statements that the Library states without proof: `DiscreteSeriesSigmaLiftStatement`,
`SigmaLiftSelfPairLFactorStatement` and `SigmaStableSupercuspidalDescentStatement`.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), registered as
`arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`; PDF page = printed page
+ 14): Theorem I.6.2, printed p. 51, and §6.3, printed pp. 54–57; Theorem III.3.1, printed
p. 201; Theorem III.4.2, printed p. 202.

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`; PDF page = printed page
+ 8): I.2.5, printed pp. 17–18; II.2.7, printed p. 67; II.4.12, printed p. 96; II.6, printed
pp. 119–135 (the comparison in arbitrary degree over function fields).

The statement is derived. It is the existence clause of Arthur–Clozel's base change
(Theorem III.4.2(a) in prime degree; the comparison of §I.6.3 in any degree) for cuspidal
classes with two special supercuspidal places, in the Library's vocabulary of weak base change.
Neither source states it in this form.
