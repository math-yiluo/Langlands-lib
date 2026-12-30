# Harris 1998 Theorem 1.2 with multiplicity: the route without purity

> **Convention update.** Read the older unrestricted chart here as a conditional route. For Frobenius at `vθ` on the normalized tower the right-frame test uses `θ.comp (starRingEnd ℂ)`. The [proved route via purity](theorem-12-purity-route.md) uses regular support. See [CM place and frame conventions](cm-frame-frobenius-conventions.md).

This note describes the route to the theorem of Clozel and Kottwitz in Henniart's form
with multiplicity (Henniart 2001, §5.5). It states the inputs of its geometric endpoint
at their point of use, with the hypotheses of the Lean statements it applies, and the
assembly of the endpoint from them. The route applies the theorems of Vogan and
Zuckerman for regular highest weight in rank at least two and even real degree. The
page of the endpoint describes Clozel's calculation over a totally real base field
and the changes of his §5.3. The route with purity and labelled Hodge–Tate weights is
described separately. [Harris 1998 Theorem 1.2 in the cuspidal case](theorem-12-cuspidal-route.md)

## Target, endpoint and reduction

- Target: `Langlands.GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement`
  ([page](../../Langlands/Galois/Harris1998MultiplicityStatement.md)). Let `E₀` be a
  totally real number field with `[E₀ : ℚ]` even, `K₀` an imaginary quadratic field and
  `E = E₀ K₀`. Let `c` be a cuspidal class of `GL_n` over `E`, `n ≥ 2`, with regular
  highest weight, conjugate self-dual, with a supercuspidal component at a finite place
  `v` whose rational residue characteristic `p` splits in `K₀`. For every prime `ℓ` and
  isomorphism `ℂ ≅ ℚ̄_ℓ` there are `a ≥ 1` and a continuous semisimple `ℓ`-adic
  representation `R` of dimension `a n` with `L(R_w, s) = L(c_w, s + (n − 1)/2)^a` at
  almost every finite place `w`. Even real degree, the supercuspidal component and
  regular highest weight are hypotheses added to Henniart's.
- Harris 1998, Proposition 4.8 and its proof (printed pp. 201–203): the proof applies
  Theorem 1.7 to representations whose infinity components are a priori arbitrary of
  cohomological type. The Remark on printed p. 202 notes that a choice of the infinity
  type of the inducing Hecke character gives, at one selected place of each
  intermediate field above a given archimedean place, the infinitesimal character of a
  one-dimensional representation, and that the components at the other places above it
  are not controlled. In the variant of the
  construction that takes the target as input, regular highest weight at every
  application comes from a stronger choice of that infinity type, with exponents at
  distance at least two at each complex place. The printed construction does not make
  this choice.
- Geometric endpoint: `Langlands.GaloisRepresentation.HarrisEvenGeometricMultiplicityStatement`
  ([page](../../Langlands/Galois/HarrisEvenGeometricMultiplicityStatement.md)). Same
  hypotheses and the same prime `ℓ` and isomorphism; the Euler polynomials are `a`-th
  powers in Clozel's arithmetic normalization (`clozelEulerPolynomial`, eigenvalues
  `q_w^{(n−1)/2} tᵢ`), with no purity, no labelled Hodge–Tate weights and no
  semisimplicity.
- Reduction: `harris1998Multiplicity_of_evenGeometric` proves that the endpoint and
  `GaloisSemisimplificationStatement` (a named input: a semisimple representation with
  the same characteristic polynomials, trivial wherever the original one is) imply the
  target. It twists by the `(n − 1)`-th power of the cyclotomic character with the
  published `geometricCyclotomicPower` and
  `HasEulerPolynomialAt.geometricCyclotomicTwist`, then semisimplifies.

The published `HarrisEvenGeometricPowerStatement`, `HarrisEvenMultiplicityReductionStatement`,
`TaylorLabelledMultiplicityRemovalStatement`, `RegularHodgeTateCoefficientDescentStatement`,
`CMHarrisKottwitzLambdaAdicStatement` and `CMHarrisKottwitzTraceComparisonStatement`
assert or use purity, labelled Hodge–Tate weights or multiplicity one. They are not on
this route.

## The inputs of the endpoint

Write `σ` for complex conjugation of `E` and `v₀` for the place of `E₀` below `v`. In
the Kottwitz modules the totally real field, there called `E`, is `E₀`, the CM field
`F` is `E` and the imaginary quadratic field `L` is `K₀`. Since `p` splits in `K₀`,
`E ⊗_{E₀} E₀,v₀ ≅ E₀,v₀ ⊗_ℚ K₀` is a product of two copies of `E₀,v₀`, so `v₀` splits
in `E` into `v` and `v̄ = σ(v)` (`Langlands.Global.Harris.conjPlace E v`), and `v ≠ v̄`.
Conjugate self-duality, `c^∨ ≅ c ∘ σ`, identifies the component of `c` at `v̄` with the
contragredient of the component at `v`, transported along `σ`; so `c` is supercuspidal
at `v̄` as well, which is the proved
`Langlands.Global.Harris.conjugateSelfDualSupercuspidalConjPlace`. Its central
character `ω` satisfies `ω ∘ σ = ω^{−1}` and is therefore unitary, which is the proved
`Langlands.Global.Harris.conjugateSelfDualUnitaryCentralCharacter`; so the local
components of `c` are unitarizable. A unitarizable supercuspidal representation is
square-integrable (the published
`Langlands.Classification.unitarizableSupercuspidal_isSquareIntegrable`); step 2
applies these results to the presentation used by the transfer. The degree `[E₀ : ℚ]`
is even and positive, so `E₀` has at least two real places.

### 1. The one-place division algebra

`Langlands.Shimura.FiniteUnitary.ClozelOnePlaceExistenceStatement n v₀`
([page](../../Langlands/Shimura/Unitary/ClozelOnePlaceExistenceStatement.md)), from Clozel
1991, Proposition 2.3 and the remark allowing the split place to be prescribed (printed
pp. 105–106). For `1 < n`, a place `v₀` split in `E` and
`Odd n ∨ 4 ∣ n ∨ (Even n ∧ Even [E₀ : ℚ])`, there is a central simple algebra with
involution of the second kind of rank `n` over `E`. It is a division algebra of
Harris's signature (`(n − 1, 1)` at one real place, definite at the others), divided at
both places `v`, `v̄` of `E` above `v₀`, and quasi-split (Clozel's maximal-Witt model) at
the other finite places of `E₀`. With `[E₀ : ℚ]` even the parity condition holds for
every `n`, so one split place suffices, as in Clozel 1991, Théorème 5.7. The statement
is proved at every rank and finite place:
`Langlands.Shimura.FiniteUnitary.clozelOnePlaceExistence`
([page](../../Langlands/Shimura/Unitary/ClozelOnePlaceExistence.md)) applies the
reduction `Langlands.Shimura.FiniteUnitary.clozelOnePlaceExistence_of_localProfile`
([page](../../Langlands/Shimura/Unitary/ClozelOnePlaceExistenceReduction.md)), whose
premise is the global realization statement
`Langlands.Shimura.FiniteUnitary.UnitaryLocalProfileRealizationStatement`, to the proof
`Langlands.Shimura.FiniteUnitary.unitaryLocalProfileRealization` of that statement.

### 2. Clozel's transfer

The input is stated in
`Langlands/Shimura/PEL/RightFrame/HarrisClozelSimilitudeTransferStatement`
([page](../../Langlands/Shimura/PEL/RightFrame/HarrisClozelSimilitudeTransferStatement.md)),
namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`, on the division
datum `D` and the Harris charts `C` of step 4 (rank `n = r + 1`). The statements of this
step and of step 4 are those of the `RightFrame` namespace, whose chart clauses use the
right-frame Kottwitz polynomial `IsKottwitzFramePolynomial`; the modules of the same
names in `Langlands/Shimura/PEL` state them with `IsKottwitzPolynomial` and are not used
by the route.

- `ClozelSimilitudeTransferStatement D C`: if `D` is a division algebra, `3 ≤ n` or `E₀`
  has a real place other than `τ₁`, `v₀` is split in `E` with the algebra divided above
  it (`IsDivisionAbove`) and `D` quasi-split at the other finite places of `E₀` (the
  form of the output of step 1), then every conjugate self-dual cuspidal class `c` of
  regular highest weight with a supercuspidal component at a place `v` above `v₀` has a
  number field `K` with `j : K → ℂ`, a finite part `π_f` over `K`, a coefficient system
  `ρ` over `K` and a small level `U` with `IsClozelSimilitudeTransfer D C c j π_f ρ U`.
  That predicate asks that `π_f` be admissible and irreducible over `K̄`, that `ρ` be
  irreducible over `K̄` and of regular highest weight
  (`Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight`), and the unramified
  matching described in the Satake comparison below.
- `ClozelMiddleDegreeOccurrenceStatement …`, with the same hypotheses, adds for the same
  `π_f`, `ρ` and `U` the occurrence `CMHarrisMiddleDegreeOccurs … ρ π_f U` of step 3
  (a predicate of the parent namespace, without polynomial); it
  takes the tower data and prerequisites of step 4 as parameters. The proved
  `clozelSimilitudeTransfer_of_middleDegreeOccurrence` shows that it implies
  `ClozelSimilitudeTransferStatement D C`. The endpoint uses the occurrence statement.

The bullets below describe the steps of Clozel's proof of these statements, for `c` as
in the target and the algebra of step 1, and the published statements for the first two
of them.

- **Universes and one presentation.** The transfer statements have their
  fields, algebra and representation carriers in universe `0` (`Type`) and take
  presentations `CuspidalSpectralPresentation.{0, 0}`, whereas the endpoint quantifies
  over `E : Type uE` and attaches the spectrum through presentations with factors in
  universe `uW`. The route takes as an input the transport of `E`, `c` and its
  presentations to universe `0` and of the conclusion back. In universe `0`,
  `HasSupercuspidalComponent` supplies a realization `S` of `c` and a presentation `P`
  of `S` whose component at `v` is supercuspidal. The proved
  `Langlands.Automorphic.cuspidalAllLocalIrreduciblePresentationExistence` gives a
  presentation `Q` of the same `S` whose components are irreducible and admissible at
  every finite place. By `conjugateSelfDualSupercuspidalConjPlace`, `c` also has a
  supercuspidal component at `v̄`, and
  `CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff` puts it on a
  presentation of the same `S`. A supercuspidal component is irreducible by definition,
  so `CuspidalSpectralPresentation.localComponent_isoClass_eq` and
  `LocalRealization.IsSupercuspidal.of_isoClass_eq` make `Q` supercuspidal at `v` and at
  `v̄`. The route uses this one presentation `Q` for the Jacquet–Langlands step and the
  stability under the involution; `CuspidalSpectralPresentation.universeLift` raises the
  factor universe of a presentation and keeps its numerical spectra.
- **Jacquet–Langlands to the division group.**
  `Langlands.Shimura.HarrisClozel.HarrisClozelGlobalJLStatement`
  ([page](../../Langlands/Shimura/Unitary/HarrisClozelGlobalJLStatement.md)), from
  Clozel 1991, Théorème 3.3(i), printed p. 108, which asks for square-integrable
  components at the places where the algebra is divided. Its binders, and how the route
  supplies them for `S` and `Q`:
  - `CentralSplitTorusCharacterStatement`: proved by
    `Langlands.GroupScheme.centralSplitTorusCharacter`.
  - Connected reductivity of the division group (`IsConnectedReductive`): an input for
    which this note names no Lean proof.
  - The unitary character `χ` of the idele class group, its norm-one condition and
    `S.realization.HasCentralCharacter χ`: `conjugateSelfDualUnitaryCentralCharacter`
    proves `ConjugateSelfDualUnitaryCentralCharacterStatement`, which gives, for the
    conjugate self-dual `S`, the witness
    `ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S` (module
    `Langlands/Automorphic/AssociatedFactorStatement`): a continuous `χ` with
    `‖χ(z)‖ = 1` for all `z` and `S.HasCentralCharacter χ`, an abbreviation of
    `S.realization.HasCentralCharacter χ`.
  - The unitary form and `OperatorDeterminantSlice.ComputesBandInnerProduct`:
    `OperatorDeterminantSlice.unitaryForm` and `OperatorDeterminantSlice.unitaryForm_inner`
    (module `Langlands/Automorphic/CuspidalUnitaryForm`), applied to `S`, this `χ` and
    the square-integrability of cusp vectors on the determinant band,
    `Langlands.Automorphic.memLp_cuspidal_toQuotient_band`.
  - `CuspidalPairPoles.IsTrivialOnSplitCentre S`: it holds mathematically because on the
    positive diagonal, which the CM conjugation fixes, `ω ∘ σ = ω^{−1}` gives `ω² = 1`,
    and continuity on this connected group makes `ω` trivial there. Its Lean witness is
    an input.
  - The algebra a division algebra, divided at `v` and `v̄` and split at the other
    finite places of `E`: to be read off from the quasi-split local models of step 1.
  - The presentation `Q`, irreducible and admissible at every finite place: from
    `cuspidalAllLocalIrreduciblePresentationExistence`, as above.
  - Square-integrable components of `Q` at `v` and `v̄`: `Q` is supercuspidal at both
    places, as above. `Langlands.Automorphic.cuspidalUnitaryLocalUnitarity` makes every
    irreducible admissible component of `Q` unitarizable, from
    `HasUnitaryCentralCharacter S`, and
    `Langlands.Automorphic.LocalRealization.isSquareIntegrable_of_isSupercuspidal`, which
    applies `unitarizableSupercuspidal_isSquareIntegrable` to the actual local
    realization, makes the components of `Q` at `v` and `v̄` square-integrable.

  It gives a closed irreducible summand `T` of the `L²` of the division group whose
  components at the split finite places are those of `Q`. The page states its scope:
  it asserts neither the stability under the involution nor the descent nor the
  extension to similitudes.
- **Stability under the involution.**
  `Langlands.Shimura.HarrisClozel.HarrisClozelInvolutionStabilityStatement`
  ([page](../../Langlands/Shimura/Unitary/HarrisClozelInvolutionStabilityStatement.md)),
  from Clozel 1991, Corollaire 3.4, printed p. 108. With the same
  `CentralSplitTorusCharacterStatement`, connected reductivity, `S` and `Q`, for a
  division algebra, `S` with conjugate self-dual class, and the `T` of the previous
  step, whose local constituents match the components of `Q` in matrix charts outside
  `v` and `v̄`, it states that `T` is stable under `x ↦ σ(x)^{−1}`, `σ` here the
  involution of the algebra.
- **Stable descent and the similitude extension.** These steps are part of
  `ClozelSimilitudeTransferStatement`; the Library states no separate statement for
  them. Clozel 1991, Proposition 4.11 (printed pp. 129–130), gives an
  irreducible automorphic representation `τ₀` of the unitary group `G₀(𝔸) = U(𝔸_{E₀})`
  that is (i) unramified outside a finite set `S` of places and there associated by base
  change to the component of the involution-stable `T` of the previous steps, and (ii)
  of nonzero Euler–Poincaré `(𝔤, K)`-characteristic at the archimedean places. Through
  the split-place matching of the Jacquet–Langlands step, (i) is the unramified
  matching of `τ₀` with `c`. Lemma 5.6 (printed pp. 137–138), from the construction of
  Labesse and Schwermer, gives an irreducible admissible representation `τ` of
  Kottwitz's similitude group `GG(𝔸)`, occurring in Clozel's spectrum
  `L²(G(ℚ) A_G \ G(𝔸))` (printed p. 134; `A_G = S(ℝ)^+`), with central character `χ` on
  the split scalar centre `S(𝔸) ≅ 𝔸^×` and whose restriction to `G₀(𝔸)` is a discrete
  sum containing `τ₀`. In §5.2, `χ` is a Dirichlet character, invariant under
  `S(ℚ) ℝ^×`, that agrees on `M(𝔸) = S(𝔸) ∩ G₀(𝔸) ≅ μ₂(𝔸)` with the restriction `ε` of
  the central character of `τ₀` (printed p. 137). On `S` the similitude multiplier `ν`
  is the square map, by (5.13)–(5.14) (printed p. 136), so a character pulled back from
  the multiplier is trivial on `M(𝔸)` and cannot give a nontrivial `ε`. At the
  unramified finite places the Hecke algebra homomorphism of (5.17) (printed p. 138) is
  compatible with this restriction. In the CM case `χ` must satisfy
  `χ_∞(−1) = (−1)^P`, `P = Σ_u P_u` with `P_u` the integers of (5.33), and Clozel takes
  `χ_∞ = 1` for `P` even and `χ_∞(x) = x` for `P` odd, letting `S(ℂ) ≅ ℂ^×` act on the
  coefficient system trivially or by `z ↦ z^{−1}` (printed p. 143). For `P` odd, `χ` is
  not trivial on `A_G`, so `τ` is not in `L²(G(ℚ) A_G \ G(𝔸))`. The extension is then
  to be read with essentially unitary automorphic representations and multiplicities
  in the automorphic forms with the prescribed central character `χ`, as in Kottwitz's
  multiplicities `m(π)` (printed p. 655) and his remark on printed p. 658, which allows
  essentially unitary representations. The twist `τ ⊗ |ν|^{−1/2}`, with `|ν|` the idelic
  absolute value of the multiplier, has central character trivial on `A_G` (on `S` it
  multiplies `χ` by `|·|^{−1}`) and is unitary; it lies in Clozel's spectrum. The
  inverse central action `z ↦ z^{−1}` of the coefficient system makes the central
  character of `τ_∞ ⊗ ρ` trivial on `A_G`, so that `(𝔤, K_∞)`-cohomology can be
  nonzero; in the cohomology it gives the coefficient system weight `1` and translates
  the weights in (5.11)–(5.12) (printed p. 144).
  What these steps supply, in the form of `IsClozelSimilitudeTransfer`: a number field
  `K` with an embedding `j : K → ℂ`; an admissible representation `π_f` of `GG(𝔸_f)` over
  `K`, irreducible after extension to `K̄` (the finite part of the transfer in the
  ordinary group coordinates of the cohomology tower); and an irreducible
  algebraic coefficient system `ρ` of `GG` over `K`, irreducible after extension to `K̄`,
  of regular highest weight because `c` has regular highest weight, such that
  `H^*(𝔤, K_∞; τ ⊗ ρ) ≠ 0` ((5.18), printed p. 139, and printed p. 143).
- **Reflex field and place labels.** The Kottwitz modules build the Shimura tower and
  its cohomology over the CM field `F = E` of the datum: the Hecke multiplicity spaces
  are representations of `Gal(Ē/E)`, and the place `v_θ` attached to
  `θ : ℂ → ℚ̄_{p₀}` is the place of `E` cut out by `θ` through the distinguished
  embedding `Φ τ₁` (`Langlands.Shimura.HarrisSignatureCharts.distinguishedEmbedding`).
  Clozel's function `p` (printed p. 134), for his CM type `Σ` and `ι₀ ∈ Σ`, is `1` at
  `ι₀`, `n − 1` at `c ι₀`, `n` on `Σ − {ι₀}` and `0` on `c(Σ − {ι₀})`, and he
  identifies his CM field with its image under `ι₀`. Kottwitz's function of the
  Library's Harris charts is `n − 1` at `Φ τ₁`, `1` at its conjugate, `n` at the other
  `Φ τ` and `0` at their conjugates (`HarrisSignatureCharts.hodgeFunction_eq`). For
  `n ≥ 3` the values `1` and `n − 1` differ, so equality of the two functions forces
  `ι₀ = c Φ τ₁` and `Σ = {c Φ τ₁} ∪ {Φ τ : τ ≠ τ₁}`: Clozel's CM type for the same
  datum is the Library's type `Φ`, induced from the chosen embedding of `K₀`, with
  `Φ τ₁` replaced by its conjugate. Since `E₀` has a second real place, `Σ` contains
  embeddings restricting to both embeddings of `K₀`, so it is not induced from one
  embedding of `K₀`, and
  `Langlands.Global.CMType.clozelReflexField_inducedFromImaginaryQuadratic` does not
  apply to it. Its partial trace is `tr_Σ(x) = tr_Φ(x) − Φ τ₁(x) + c Φ τ₁(x)`. By
  `Langlands.Global.CMType.partialTrace_inducedFromImaginaryQuadratic`, `tr_Φ(x)` is the
  image of `Tr_{E/K₀}(x)` under the chosen embedding of `K₀`, which lies in `Φ τ₁(E)`;
  and `Φ τ₁(x)` and `c Φ τ₁(x)` lie in `Φ τ₁(E)` because a CM field is stable under
  complex conjugation. So the reflex field of `Σ` lies in `Φ τ₁(E)`, and Clozel's
  compositum `F_c R` (§5.2, printed p. 134, where he uses `n > 2`), with `F_c`
  identified with `ι₀(E) = Φ τ₁(E)`, is the distinguished image of `E`. The field of
  the actual Kottwitz cocharacter class is computed in the Library by
  `Langlands.Shimura.CentralSimpleUnitaryData.kottwitzCocharacterReflexField_eq_distinguishedImage`
  ([page](../../Langlands/Shimura/Unitary/CocharacterReflexField.md)): under
  `3 ≤ n ∨ ∃ τ, τ ≠ CH.distinguished` it is the image of `E` under the distinguished
  embedding. For `n = 2` the hypothesis holds because `E₀` has a second real
  embedding, as in
  `Langlands.Shimura.FiniteUnitary.realReflexField_eq_distinguishedImage_of_onePlaceParity`.
  The embeddings `ι₀` and `Φ τ₁` have the same image in `ℂ`, so these computations
  identify the field but not the places. The places differ by conjugation: by
  `Langlands.Shimura.KottwitzDual.harrisPlace_conjugate`, the place cut out through the
  conjugate embedding is the conjugate place. Hence, for `n ≥ 3`, Clozel's place `u` of
  his CM field below the place of the reflex field given by `θ`, read through `ι₀`, is
  the conjugate `v̄_θ` of the Library's `v_θ`.
- **Satake comparison at the good places.**
  - *Clozel's computation.* In (5.9), printed p. 136, the representation `r` of the
    dual group is `St^* ⊗ ⨂_{j ≠ j₀} det^{−1} ⊗ z^{−1}`, with `St^*` the dual of the
    standard representation at the distinguished factor `j₀`. So (5.27)–(5.28),
    printed p. 141, give at Clozel's place `u` the parameter action
    `(r ∘ φ_u(τ_p))(Φ_u) = t_{π_c,u}^{−1} · ω_{c,u}(ϖ_u)^{−(d−1)} β_u(ϖ_u)^{−1}`, with
    the inverse Satake matrix, the central character `ω_c` and the character `β` of
    Clozel's construction. Over a totally real base, (5.29) replaces `t_{π_c,u}^{−1}`
    by `t_{π_c,u}` up to permutation, by the ordinary self-duality of `π_c`. Clozel's
    §5.3 says that the rest of the proof is identical (printed p. 143). Under its
    hypothesis `π_c ≅ σπ_c^∨`, `t_{π_c,u}^{−1}` is, up to permutation, the Satake
    matrix at `ū`. For `n ≥ 3`, `u = v̄_θ`, so this is the Satake matrix of `c` at
    `v_θ`.
  - *The right-frame polynomial.* The ordinary component `π_{p₀}` is the pullback
    of the transferred frame component by `g ↦ op(g⁻¹)`. This sends the ordinary
    hyperspecial level to the frame level and transports the volume-one spherical
    Hecke algebra. The frame double coset of the cocharacter becomes the ordinary
    double coset of the negative cocharacter. The pinned dual-group representation
    is then the dual of the original one, with the same scalar `s^{f(n−1)}` for
    geometric Frobenius. This gives `IsKottwitzFramePolynomial`, in
    `Langlands.Shimura.KottwitzDual`. For a chart `ch`, a square root `s` of `p₀` in
    `K̄` and `P ∈ K[X]`, the relation asks for a principal-series parameter `ξ` of
    `π_{p₀}` (`HasPrincipalSeriesParameter`) and a normalized lift `t` of `ξ`
    (`IsNormalizedLift`) for which the image of `P` in `K̄[X]` is
    `kottwitzFramePolynomialOf θ hΦ nfun hconj s.1 t`. The factor `s^{f(n−1)}`
    uses the local degree `f` of the reflex field and the Shimura dimension `n − 1`.
    `kottwitzFrameFrobenius_eq` expresses the transported operator as this factor
    times the inverse of the original pinned representation evaluated at the same
    lifted Frobenius. The characteristic polynomial is unchanged by taking the
    transpose on the dual space. At the fixed ordinary lift, the transported
    roots are `p₀^{f(n−1)}/b` for the roots `b` of the original normalized
    operator, with their multiplicities. [KottwitzFramePolynomial](../../Langlands/Shimura/Unitary/KottwitzFramePolynomial.md).
  - *The chart calculation.* For `n ≥ 3`, `kottwitzPolynomialOf_harrisCharts`
    computes the original roots at that lift as `α(s,t) b_j^{f/f_w}`. Here `b_j`
    runs over `UnramifiedChart.baseChangeParameter s ξ v_θ`, `f_w` is the inertia
    degree of `v_θ`, and `α(s,t)` is the product of `s^{f(n−1)}` with the pairing
    of `t` and the Frobenius norm of `harrisBaseWeight`. Thus the roots for the frame
    cocharacter are `p₀^{f(n−1)}/(α(s,t) b_j^{f/f_w})`. The orbit hypotheses
    `hper` and `horb` identify the embeddings cutting out `v_θ` as a single
    Frobenius orbit of length `f_w`. They follow from
    `frobeniusOrbitsArePlaces_of_isUnramifiedAt` at a prime unramified in `E`.
    [KottwitzHarrisComparison](../../Langlands/Shimura/Unitary/KottwitzHarrisComparison.md).
  - *The exponent.* `kottwitzPolynomialOf_harris_baseChangeParameter_of_preserves` gives
    the exponent `1` under the hypothesis `hR` that every Frobenius power fixing `Φ τ₁`
    preserves Kottwitz's function. The Library proves, with no rank bound,
    `HarrisSignatureCharts.fixingSubgroup_le_hodgeStabilizer` (module
    `Langlands/Shimura/Unitary/Reflex`): every automorphism of `ℂ` fixing `Φ τ₁(E)`
    pointwise preserves Kottwitz's function. The Frobenius permutation is
    `i ↦ θ⁻¹ ∘ Frob ∘ θ ∘ i` (`KottwitzDualGroup.md`), so on embeddings with values in
    `ℚ̄` a power `F^r` is composition with `φ^r` for an element `φ` of `Gal(ℚ̄/ℚ)` (as on
    the page of `KottwitzHarrisComparison`); if `F^r` fixes `Φ τ₁`, then `φ^r` fixes `Φ τ₁(E)`
    pointwise, and an automorphism of `ℂ` extending `φ^r` preserves Kottwitz's function.
    This gives `hR`. This note names no Lean lemma for the passage from Frobenius powers
    to automorphisms of `ℂ`, so `hR` at `Φ τ₁` rests on this justification. The matching
    clause below is stated directly on the roots and does not use it.
  - *The square root.* Over `K̄` embedded in `ℂ` through an extension of `j`, the
    positive choice of `s` gives the positive real factor `q_{v_θ}^{(n−1)/2}` when
    `f = f_w`. The polynomial is independent of the choice of `s`, by the
    simultaneous change of sign of `s` and the central correction of `t` in
    `IsKottwitzFramePolynomialOver.neg`.
  - *The matching clause.* The unramified matching of `IsClozelSimilitudeTransfer` is
    stated directly on the roots, for every `n ≥ 2`: there are a finite set `S₁` of
    primes, an algebraic Hecke character `μ` of `E` (integral infinity type,
    `Harris.IsAlgebraic`) and a spectrum `s` of `c` (`HasSpectralSystem`) such that, at
    every prime `p₀ ∉ S₁` at which `E` is unramified, for every unramified chart whose
    level is the `p₀`-component of `U`, every local component `π_{p₀}` of `π_f` and every
    place `w = v_θ` outside the exceptional set of `s`: `π_{p₀}` is spherical, a right-frame
    Kottwitz polynomial `P ∈ K[X]` exists, and every such polynomial has,
    through `j`, the roots `q_w^{(n−1)/2} μ_w(ϖ_w) tᵢ(c, w)` for every uniformizer `ϖ_w`
    at `w`, with `tᵢ(c, w)` the eigenvalues of `s` at `w`. It comes from the unramified
    matching of Proposition 4.11(i), through Lemma 5.6 and the Jacquet–Langlands step.
    Transport of the frame component and the Hecke double coset preserves the value
    computed by (5.27)–(5.31). The `tᵢ(c,w)` come from this source computation and the
    place identification above. The `b_j` in the chart calculation are coordinates of
    the ordinary lift. The scalar in the matching is the value of one algebraic Hecke
    character, times Kottwitz's twist by `Z`, the factor `q_w^{(n−1)/2}` (Clozel's
    (5.10), printed p. 136, and Kottwitz 1992, printed p. 656). In §5.3 the character
    `χ` may have nontrivial infinity type. When Clozel's parity `P` is odd, the
    coefficient system has weight `1`
    (printed pp. 143–144).
  - *Rank two.* The rank bound `3 ≤ n` of `kottwitzPolynomialOf_harrisCharts`, and of
    the theorems it rests on (`kottwitzPolynomialOf_harris`,
    `kottwitzPolynomialOf_harris_baseChangeParameter`, its `_of_preserves` form and
    `localDegree_eq_inertiaDegree_harris`), enters only through
    `frobeniusPerm_pow_localDegree_harris`, which shows that `F^f` fixes `Φ τ₁`: for
    `n ≥ 3` the conjugate of `Φ τ₁` is the only embedding at which Kottwitz's function
    is `1`. The product calculation beneath it has no rank bound.
    `kottwitzCharpoly_harris` concerns an abstract CM permutation `G`, a Kottwitz
    function `h` with `h(τ, true) + h(τ, false) = n` for every `τ` (`hsum`), a power
    `G^f` that preserves `h` (`hGf`), `h(τ₁, false) = 1` and `h(τ, false) ∈ {0, n}` for
    `τ ≠ τ₁` (the Lean statement names the distinguished index `τ0`; the index
    `(τ, false)` stands for the conjugate of `Φ τ`). It assumes moreover that `G^f` fixes
    `(τ₁, true)` and writes the original
    characteristic polynomial at the ordinary torus lift as the product over the positions `j`
    of `X − s^{f · dim} ⟨N(t̂), a₀⟩ ⟨N(t̂), e_{τ₁,j}⟩`;
    `cocharPairing_normCochar_posCochar_harris` identifies `⟨N(t̂), e_{τ₁,j}⟩` with the
    `(f/f_w)`-th power of the position value at `(v_θ, j)` when `F^f` fixes `Φ τ₁`,
    under `hper` and `horb`. For `n = 2` the fixing hypothesis has the following
    justification, through the same passage to automorphisms of `ℂ`: `F^f` preserves
    Kottwitz's function (`hodgeOrbitDegree_preserves`), and
    `HarrisSignatureCharts.hodgeStabilizer_le_fixingSubgroup` proves, when `3 ≤ n`
    or the totally real field has a second real place, as `E₀` has here, that every
    automorphism of `ℂ` preserving Kottwitz's function fixes `Φ τ₁(E)` pointwise;
    through the description of Frobenius powers by `Gal(ℚ̄/ℚ)` above, `F^f` fixes
    `Φ τ₁`. The scaled inverse formula applies to the resulting roots in rank two.
    The matching clause covers `n = 2` directly, with the
    two roots `q_w^{1/2} μ_w(ϖ_w) tᵢ(c, w)`. In rank two Kottwitz's function
    takes the value `1` at both `Φ τ₁` and its conjugate, and the inverse of a pair of
    parameters is the pair divided by its product, the value of the central character;
    so here the two labellings differ by a scalar only.

### 3. The occurrence

The occurrence is the predicate `CMHarrisMiddleDegreeOccurs … ρ π_f U` of
`Langlands/Shimura/PEL/HarrisClozelSimilitudeTransferStatement`, asserted for the `π_f`,
`ρ` and `U` of the transfer by `RightFrame.ClozelMiddleDegreeOccurrenceStatement`
(step 2): for every prime `ℓ`, every
choice of the derived-category instances and every place `λ` of `K` above `ℓ`, the
fixed-vector comparison in degree `n − 1` implies that the Hecke multiplicity space
`cmHarrisLambdaTowerHeckeMultiplicity` of `π_f ⊗_K K_λ` in degree `n − 1` at `U` is
nonzero. Its mathematical content is as follows. Kottwitz's multiplicity space at a level `U` is
`W^i(π_f) = Hom_{𝓗_U}(π_f^U, H^i(S_U(ℂ), ρ))`, and Matsushima's formula gives
`W^i(π_f) ⊗ ℂ ≅ ⊕_{π_∞} m(π_f ⊗ π_∞) H^i(𝔤, K_∞; π_∞ ⊗ ρ)` (Kottwitz 1992, printed
p. 655). For the `π_f` of step 2 and a level `U` with `π_f^U ≠ 0`, the occurrence of
`τ` in the discrete spectrum with nonzero `(𝔤, K_∞)`-cohomology, concentrated in degree
`n − 1` by step 4, makes `W^{n−1}(π_f) ≠ 0`. With the comparison between `λ`-adic
cohomology and the cohomology of the complex points, and the fixed-vector comparison in
degree `n − 1`, the Library's Hecke multiplicity space
`cmHarrisLambdaTowerHeckeMultiplicity` in degree `n − 1`, built from the tower data and
prerequisites listed at the start of step 4, at `U` and at the place `λ` of `K` above
`ℓ` cut out by `ιℓ ∘ j`, is then nonzero: under these comparisons it is
`W^{n−1}(π_f) ⊗_K K_λ`.

### 4. Kottwitz's theorem without purity

**The tower data and its prerequisites.** The statements of this step, the Hecke
multiplicity spaces `cmHarrisLambdaTowerHeckeMultiplicity` and
`cmHarrisLambdaHeckeMultiplicityObjects` of step 3 and of the assembly, and the
predicates `CMHarrisLambdaTowerFixedVectorComparison`,
`CMHarrisLambdaCohomologyUnramifiedAt` and `CMHarrisLambdaCohomologyContinuous` are all
built from one set of data on the tower `cmGeometricSchemeTower` (namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`), which the route fixes once and uses
throughout:

- the division datum `D : CentralSimpleUnitaryData E₀ E A n` of step 1, with
  `Module.Finite ℚ A`; an embedding `τ₀ : K₀ → ℂ` and Harris's charts
  `C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E₀ (algebraMap K₀ E) τ₀)`;
  the coefficient number field `K` and the algebraic representation `ρ` of the
  similitude group on a finite-dimensional `K`-space;
- the geometric prerequisites in universe `0`, all proved in the Library:
  `pullbackTensorComparisonIsIso`, `pullbackTensorComposition`,
  `pullbackTensorUnitCoherence`, `explicitPullbackTensorAssociativity`,
  `tensorMonoidalLeftUnitorComparison` and `pullbackTensorSymmetry` (namespace
  `Langlands.Scheme.Modules`); `picardZeroPullback`, `mumfordBundlePicardZero`,
  `picardZeroUniversalBaseChange`, `dualAbelianBaseChangeNaturality`,
  `polarizationBaseChange`, `relativeFiniteWeilTransition` and `torsionFiniteEtale`
  (namespace `Langlands.AbelianScheme`); and
  `Langlands.Global.rationalProfiniteIntegerAdeleComparison`;
- the relative dual statements `RelativeDualSchemeExistenceStatement.{0}` and
  `RelativeDualSchemeGeometryStatement.{0}`, proved by
  `Langlands.AbelianScheme.relativeDualSchemeExistence` and
  `Langlands.AbelianScheme.relativeDualSchemeGeometry`;
- `q : CMRepresentabilityStatement D C …` (module
  `Langlands/Shimura/PEL/HarrisTaylorCMRepresentabilityStatement`): at every
  sufficiently small level the normalized CM presheaf is represented by a smooth
  projective scheme. It is stated in the Library without proof and is an input. For a
  division algebra, `divisionCMRepresentabilityStatement_of_premiseStatements` (module
  `Langlands/Shimura/PEL/HarrisTaylorCMDivisionPremiseStatements`) reduces it to three
  statements (quasi-projective representability, Artinian lifting and discrete
  valuative existence), which are also stated without proof;
- `hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C … U.obj`, the coarse
  rigidity at every small level. The theorem `cmSmallLevelRigidity` (module
  `Langlands/Shimura/PEL/HarrisTaylorCMSmallLevelRigidityProof`) proves Harris–Taylor's
  small-level rigidity `CMSmallLevelRigidityStatement` for the same `D` and `C` from the
  geometric prerequisites listed above, and `CMSmallLevelRigidityStatement.rigid`
  (module `Langlands/Shimura/PEL/HarrisTaylorCMSmallLevelRigidityStatement`) turns it
  into the witness `hRigid` at every small level;
- the derived-category instances: for each prime `ℓ`, `HasDerivedCategory.{wS}` on the
  étale module sheaves with coefficients `HarrisCoefficientIntegers K ℓ` on the scheme
  of the tower at every small level, and `HasDerivedCategory.{wR}` on
  `ModuleCat.{0} (HarrisCoefficientIntegers K ℓ)`. The statements below quantify over
  these instances in their conclusions. The route instantiates them with Mathlib's
  `HasDerivedCategory.standard`, which provides them for `wS = wR = 1`, the schemes of
  the tower lying in `Scheme.{0}` and the coefficient rings in `Type`.

In `Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzRegularStatement`
([page](../../Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzRegularStatement.md)),
namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`, with the vanishing
statement taken from the parent namespace
(`Langlands/Shimura/PEL/HarrisTaylorCMKottwitzRegularStatement`), three statements at a
fixed small level `U` (`SmallCMLevel D`), for these data. Their common hypotheses: the algebra is a
division algebra (every nonzero element is a unit), `3 ≤ n` or `E₀` has a real place
other than the distinguished one `τ₁` (here it has, `[E₀ : ℚ]` being even), `ρ` is
irreducible after extension to `K̄`, and `π_f` is
admissible and irreducible after extension to `K̄`. The second and third add
`AlgebraInvolution.IsRegularHighestWeight n ρ`.

- `CMHarrisKottwitzTraceIdentityStatement` (Kottwitz 1992, (5.1)–(5.6)). Its clauses
  are stated through polynomials `H_i` (`i ≤ 2(n − 1)`) over `K_λ` with
  `CMHarrisKottwitzFrobeniusComparison` at a place `v` of `F`: in every degree
  `0 ≤ i ≤ 2(n − 1)` the level cohomology is unramified at `v`
  (`CMHarrisLambdaCohomologyUnramifiedAt`), and, under the fixed-vector comparison in
  degree `i`, `W^i(π_f)_λ` is finite-dimensional with characteristic polynomial of geometric
  Frobenius `H_i`. So `H_i` is the actual characteristic polynomial in degree `i` only
  under the fixed-vector comparison in that degree. `CMHarrisKottwitzTraceIdentity`
  then asks that the `H_i` be monic, with alternating characteristic rational function
  `P^a` through an embedding `K_λ → ℂ`. There are an integer `a` and a finite set `S`
  of primes such that: for every coefficient place `λ` above `ℓ` there are an auxiliary
  place of `F` above a prime `p ≠ ℓ` and polynomials `H_i` with the Frobenius comparison
  there satisfying the identity with a monic polynomial of positive degree, and
  `W^i(π_f)_λ = 0` for `i > 2(n − 1)` under the fixed-vector comparison in degree `i`;
  and at every prime `p₀ ∉ S` where `F` is unramified, for every unramified chart whose
  level is the `p₀`-component of `U` (`U = K_{p₀} × K^{p₀}`) and every local component
  `π_{p₀}` with `π_f ≅ π_{p₀} ⊗ π^{p₀}`, at every place `v_θ` above `p₀` and coefficient
  place above `ℓ ≠ p₀`: if `a ≠ 0` then `π_{p₀}` is spherical. For every right-frame
  Kottwitz polynomial `P` (`IsKottwitzFramePolynomial` of `π_{p₀}`), there are
  polynomials `H_i` with the Frobenius comparison at `v_θ`
  satisfying the identity with `P`, for every `a` including `a = 0`; and when `π_{p₀}`
  is not spherical there are such `H_i` satisfying the identity with `P = 1`. Under the
  fixed-vector comparisons in all degrees this says that `Σ_i (−1)^i W^i(π_f)_λ` has
  characteristic rational function `P^a`. No weight clause.
- `CMHarrisKottwitzRegularVanishingStatement`, an input. For every coefficient place
  `λ` and every `i ≠ n − 1`, under the fixed-vector comparison in degree `i`,
  `W^i(π_f)_λ = 0`.
- `CMHarrisKottwitzRegularMiddleDegreeStatement` (Kottwitz 1992, printed p. 658). There
  is an integer `a` such that, for every coefficient place `λ`, `W^i(π_f)_λ = 0` for
  `i ≠ n − 1` under the fixed-vector comparison in degree `i`, and, under the
  fixed-vector comparisons in all degrees, `a ≠ 0` exactly when `W^{n−1}(π_f)_λ ≠ 0`.
  There is a finite set `S` of primes such that, if `a ≠ 0`, at every prime `p₀ ∉ S`
  where `F` is unramified, with an unramified chart whose level is the
  `p₀`-component of `U` and a local component `π_{p₀}` with
  `π_f ≅ π_{p₀} ⊗ π^{p₀}`, `π_{p₀}` is spherical. For every `θ`, right-frame
  Kottwitz polynomial `P` and coefficient place `λ` above `ℓ ≠ p₀`, given the
  fixed-vector comparisons in all degrees, the continuity of the level-`U` cohomology in
  degree `n − 1` (`CMHarrisLambdaCohomologyContinuous`) and the finite dimensionality of
  the Hecke multiplicity space in degree `n − 1`, the representation
  `cmHarrisLambdaHeckeMultiplicityObjects` in degree `n − 1` is unramified at `v_θ`
  with Euler polynomial the reverse of `P^{|a|}`. The theorem
  `cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` proves this statement from the
  two above.

The vanishing is to be proved by the reduction from `GG` to `SU(n − 1, 1)`. One
removes the positive similitude factor, the compact factors at the definite places and
the centre `U(1)` of `U(n − 1, 1)`. Matsushima's formula then applies, with the
comparison between `λ`-adic cohomology and the cohomology of the complex points.
Vogan–Zuckerman 1984, Theorem 5.6, gives `A_q(λ)` with `l` a Cartan subalgebra for a
regular highest weight. The Cartan subalgebras of `k` are Cartan subalgebras of the Lie
algebra of `SU(n − 1, 1)`, so `l ∩ p = 0`, and Theorem 5.5 gives cohomology only in degree
`R = dim(u ∩ p) = n − 1`. These theorems are stated for connected semisimple groups with
finite centre, which is why the reduction to `SU(n − 1, 1)` is needed. Kottwitz
establishes purity (Deligne) at the beginning of §5, printed p. 661, and uses it in §6,
printed p. 664, to exclude cancellation between degrees in (6.1); the trace calculation
(5.1)–(5.6) does not use the weights, and the vanishing makes the exclusion of
cancellation unnecessary.

## Assembly of the endpoint

Fix `ℓ` and `ιℓ : ℂ ≅ ℚ̄_ℓ`, and let `λ` be the place of `K` above `ℓ` cut out by
`ιℓ ∘ j`.

1. **Transfer and level.** Apply `RightFrame.ClozelMiddleDegreeOccurrenceStatement`, with the tower
   data and prerequisites listed at the start of step 4 (`D`, `C`, the proved geometric
   and relative dual statements, the representability input `q`, and the rigidity
   witness `hRigid` given by `cmSmallLevelRigidity` and
   `CMSmallLevelRigidityStatement.rigid`), to the algebra of step 1, to `c` and to `v`.
   It gives `K`, `j`, `π_f`, `ρ` and a small level `U` with
   `RightFrame.IsClozelSimilitudeTransfer D C c j π_f ρ U` and
   `CMHarrisMiddleDegreeOccurs … ρ π_f U`.
   Choose a finite set `S₂` of primes such that at every prime `p₀ ∉ S₂`, `F` is
   unramified at `p₀`, the `p₀`-component of `U` is the level of an unramified chart at
   `p₀` (`UnramifiedChart`), and `π_f ≅ π_{p₀} ⊗ π^{p₀}`. Apply the statements of step 4
   at this `U`, for this `K`, `ρ` and `π_f`, with the same data and the standard
   derived-category instances; the Hecke multiplicity spaces below are those of the same
   data at the same `U`. The fixed-vector comparisons in all degrees
   (`CMHarrisLambdaTowerFixedVectorComparison`) are inputs.
2. **Positivity.** `CMHarrisMiddleDegreeOccurs … ρ π_f U`, at `ℓ`, the standard
   derived-category instances and `λ`, with the fixed-vector comparison in degree
   `n − 1`, gives that `cmHarrisLambdaTowerHeckeMultiplicity` of `π_f ⊗_K K_λ` in degree
   `n − 1` at `U` is nonzero. With the fixed-vector comparisons in all degrees, the
   equivalence in `RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement` between `a ≠ 0` and the
   nontriviality of this same space gives `a ≠ 0`, and the multiplicity of the endpoint
   is `|a| > 0`.
3. **Euler polynomials.** Let `p₀ ∉ S ∪ S₁ ∪ S₂`, `p₀ ≠ ℓ`, and `w = v_θ` a place of `E`
   above `p₀` outside the exceptional set of the spectrum `s` of the matching clause;
   `π_{p₀}` is spherical by step 4. Take the right-frame polynomial `P` for this
   component given by `RightFrame.IsClozelSimilitudeTransfer`. With the
   continuity and finite dimensionality in degree `n − 1` as inputs,
   `W := W^{n−1}(π_f)_λ` (`cmHarrisLambdaHeckeMultiplicityObjects`) is unramified at
   `w`, and geometric Frobenius has characteristic polynomial `P^{|a|}` on it
   (Clozel 1991, printed p. 142). By the matching
   clause of `RightFrame.IsClozelSimilitudeTransfer`, for every `n ≥ 2`, its eigenvalues are the
   `q_w^{(n−1)/2} tᵢ(c, w) μ_w(ϖ_w)`, each with multiplicity `|a|`, and `W` has
   dimension `|a| n`. Here `IsKottwitzFramePolynomial.monic_and_natDegree` gives
   the degree of `P`, which is `n` for the signature `(n − 1, 1)`.
4. **Removing the scalar.** The theorem
   `Langlands.GaloisRepresentation.algebraicHeckeCharacterAvatar`
   ([page](../../Langlands/Galois/AlgebraicHeckeCharacterAvatarProof.md)) proves
   `AlgebraicHeckeCharacterAvatarStatement`
   ([page](../../Langlands/Galois/AlgebraicHeckeAvatarStatement.md)) for every algebraic
   Hecke character of a CM field, of any weight. Applied to `μ`, which is algebraic
   (`Harris.IsAlgebraic`) by the matching clause, it gives a number field `L_μ` with an
   embedding `ι : L_μ → ℂ`, the finite set `S_μ` of places where `μ` is ramified, values
   `b_w ∈ L_μ^×` with
   `μ_w(ϖ_w) = ι(b_w)` for `w ∉ S_μ`, and continuous `λ'`-adic characters `ψ_{λ'}` for
   all finite places `λ'` of `L_μ`; when the residue characteristics of `w ∉ S_μ` and
   `λ'` differ, `ψ_{λ'}` is trivial on inertia at `w` and sends every geometric
   Frobenius lift at `w` to `b_w` (`IsUniformHeckeAvatar`;
   `IsUniformHeckeAvatar.isLambdaAdicRealization` gives the convention that a
   uniformizer matches geometric Frobenius). Only the finite-part values `b_w` lie in a
   number field: if the infinity type of `μ` is nonzero, `μ` is nontrivial on a
   connected archimedean factor and has uncountable image. Clozel's prescription on
   printed p. 142, which adjoins the values of `α_E` to the field `L` of Théorème 5.3,
   belongs to the totally real case, where `α_E` is an Artin character. Let `λ'` be the
   place of `L_μ` cut out by `ιℓ ∘ ι`. The completions `K_λ` and `L_{μ,λ'}` embed
   continuously in `ℚ̄_ℓ`, extending `ιℓ ∘ j` and `ιℓ ∘ ι`. Extend the scalars of `W`
   and of `ψ_{λ'}` to `ℚ̄_ℓ` along these embeddings and twist `W` by `ψ_{λ'}^{−1}`, as
   the published `harrisKottwitzInverseTwist` does for collections over one coefficient
   field (for a single coefficient number field, the compositum of `j(K)` and `ι(L_μ)`
   in `ℂ` serves). The result `R` has, at almost every `w`, the eigenvalues
   `q_w^{(n−1)/2} tᵢ(c, w)`, each with multiplicity `|a|`: through `ιℓ`, its Euler
   polynomial is the `|a|`-th power of `clozelEulerPolynomial` for the spectrum `s`
   (`HasSpectralSystem.{0, 0} c s`; `universeLift` raises the factor universe of the
   presentation that carries `s` to `uW` and keeps its spectrum), which is
   `IsClozelAssociatedAt`. This is the conclusion of the endpoint at `ℓ` and `ιℓ`, up
   to the transport between universes. The matching clause gives the direct
   parameters at `v_θ` on the geometric Frobenius action there.

Proved in their modules: the reductions `harris1998Multiplicity_of_evenGeometric` and
`RightFrame.cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity`; the one-place
division algebra `clozelOnePlaceExistence` (through `clozelOnePlaceExistence_of_localProfile`
and `unitaryLocalProfileRealization`); the reflex-field computations; the
presentation results `cuspidalAllLocalIrreduciblePresentationExistence`,
`hasSupercuspidalComponent_iff`, `localComponent_isoClass_eq` and `universeLift`;
`centralSplitTorusCharacter`; the results `conjugateSelfDualUnitaryCentralCharacter`,
`conjugateSelfDualSupercuspidalConjPlace`, `OperatorDeterminantSlice.unitaryForm` and
`OperatorDeterminantSlice.unitaryForm_inner` with `memLp_cuspidal_toQuotient_band`,
`cuspidalUnitaryLocalUnitarity` and `LocalRealization.isSquareIntegrable_of_isSupercuspidal`
used for the Jacquet–Langlands step; the geometric and relative dual prerequisites of
the tower listed in step 4, and the small-level rigidity `cmSmallLevelRigidity` with
`CMSmallLevelRigidityStatement.rigid`; `kottwitzCharpoly_harris`,
`kottwitzPolynomialOf_harrisCharts`, `kottwitzFrameFrobenius_eq`,
`IsKottwitzFramePolynomial.monic_and_natDegree`,
`frobeniusOrbitsArePlaces_of_isUnramifiedAt` and
the stabilizer results `fixingSubgroup_le_hodgeStabilizer` and
`hodgeStabilizer_le_fixingSubgroup`;
`RightFrame.clozelSimilitudeTransfer_of_middleDegreeOccurrence`;
and the avatars `algebraicHeckeCharacterAvatar` of step 4 of the assembly. Stated in the
Library without proof, and inputs of the route:
`RightFrame.ClozelMiddleDegreeOccurrenceStatement` (steps 2 and 3), which
implies `RightFrame.ClozelSimilitudeTransferStatement`; `CMRepresentabilityStatement` (or, through its
reduction for division algebras, the three statements named in step 4),
`RightFrame.CMHarrisKottwitzTraceIdentityStatement` and
`CMHarrisKottwitzRegularVanishingStatement` (step 4); and `GaloisSemisimplificationStatement` for the reduction. The published
`HarrisClozelGlobalJLStatement` and `HarrisClozelInvolutionStabilityStatement`, also
stated without proof, are the first steps of Clozel's proof of the transfer; there the
connected reductivity of the division group, the split-centre witness
`CuspidalPairPoles.IsTrivialOnSplitCentre S` and the translation of the local conditions
of step 1 into their division and splitting hypotheses enter, and the stable descent and
the similitude extension follow them. Further inputs of the geometric endpoint, stated
here mathematically: the transport between universes; the choice of `S₂` in the level
step; and the fixed-vector, continuity and finiteness comparisons.

## Sources

- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.5, printed pp. 178–179. Registered
  `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
  `n < p`*, Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed
  pp. 201–203, with the Remark on printed p. 202. Registered
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- L. Clozel, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), Proposition 2.3,
  Théorème 3.3(i) and Corollaire 3.4 (printed p. 108), Proposition 4.11(i)–(ii)
  (printed pp. 129–130), §§5.1–5.3 including the function `p` and the reflex field
  and the spectrum `L²(G(ℚ) A_G \ G(𝔸))` (printed p. 134), (5.9)–(5.14) (printed
  p. 136), Lemma 5.6 and the character `χ`
  (printed pp. 137–138), (5.17)–(5.18) (printed pp. 138–139), (5.24)–(5.31) (printed
  pp. 140–141), the system `W^{n−1} ⊗ α_E`
  (printed p. 142) and (5.32)–(5.33) with the character `χ` (printed p. 143), Théorèmes
  5.3 and 5.7. Registered `clozel-1991-selfdual-galois`, SHA-256
  `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), the multiplicity spaces and Matsushima's formula
  (printed p. 655), the definition of `V(π_p, E_v)` (printed p. 656), Theorem 1 and the
  remark on printed p. 658, §§5–6 ((5.1)–(5.6), printed pp. 661–663; (6.1), printed
  p. 664). Registered `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
- R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. 269
  (1984), §2.1, Lemma 2.1.2 and Theorem 2.1.3, printed p. 294, and §2.2,
  formula (2.2.1), printed p. 295, for the extreme weight and normalized
  spherical trace. Registered `kottwitz-1984-shimura-varieties-twisted-orbital-integrals`,
  SHA-256 `06865acdd7ae68219ae05b5bd6bab99ab4c44f770326a22e88338d1b0be5bd7a`.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura
  Varieties*, Princeton University Press (2001), III.1, printed pp. 90–91, and III.2,
  printed pp. 94–96, for the frame and Hecke actions. Registered
  `harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
  `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
- D. A. Vogan, Jr. and G. J. Zuckerman, *Unitary representations with non-zero
  cohomology*, Compositio Math. 53 (1984), Proposition 5.4, Theorems 5.5 and 5.6,
  printed pp. 74–75. Registered `vogan-zuckerman-1984-unitary-nonzero-cohomology`,
  SHA-256 `ccaaf5ad243ccb85d3db629ff7677ca5b80b7e2d71e502d21fa1b773863b78a4`.
