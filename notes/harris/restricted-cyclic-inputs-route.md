# Restricted cyclic inputs of Harris's Proposition 4.8: routes by simple trace formulas

This note fixes proof routes for three global cyclic statements after Arthur–Clozel,
Chapter III, in the restricted forms that the proof of Harris's Proposition 4.8 applies:
stable descent, automorphic induction, and the compatibility of a weak transfer with local
components at the complex places and at the special places. The routes use simple trace
formulas (test functions with a cusp form at one place and regular elliptic support at
another), their twisted forms, and L-functions of pairs with their gamma factors. They do
not use the invariant trace formula, global or local, nor the comparison of the discrete
parts of two trace formulas (Arthur–Clozel, Chapter II, (17.7)–(17.8)). In particular the
elliptic orbital integrals of the cusp forms at the special places are computed directly
(R2, K5, item 4), and not from the orbital expansion of Arthur, whose proof uses the
invariant local trace formula.

A note is not a Lean result. Where this note says that the Library proves something, the
declaration is named and was read in the Library; everything else is a route, with its source.
What the note says the Library lacks describes the Library as read on 1 December 2026.
The unrestricted statements and their decomposition are described in
[Arthur–Clozel cyclic transfer inputs to Harris Proposition 4.8](../henniart/arthur-clozel-proposition48-cyclic-transfer.md);
the Library's twisted trace formula in
[The twisted trace formula and cyclic base change](../automorphic/twisted-trace-formula-and-base-change.md).

## Setting

`F ⊂ E` are CM number fields, `E/F` is Galois and cyclic of prime degree `ℓ` with generator
`σ`, and `κ` is a Hecke character of `F` whose kernel is the group of norms from `E`
(`HeckeCharacter.HasNormKernel`). `v₀` is a finite place of `F` with `v₀ ≠ conjPlace v₀`; each
of `v₀` and `v₀' = conjPlace v₀` has a single place of `E` above it, `w₀` and `w₀'`, so the two
local extensions are fields, inert or ramified. All infinite places are complex and split
completely in `E`. Cuspidal classes have unitary central character and are supercuspidal at
the places of this pair. In Proposition 4.8 the pair of auxiliary places has a single place
above it in every step of the tower (Harris, *The local Langlands conjecture for `GL(n)` over a
`p`-adic field, `n < p`*, 1998, printed p. 200; Henniart, *Sur la conjecture de Langlands locale
pour `GL_n`*, J. Théor. Nombres Bordeaux 13 (2001), printed p. 177).

Why the unrestricted proofs are not followed. Arthur and Clozel prove all parts of
Theorem III.4.2 together, by induction on the rank, from the identity (17.8) between the
discrete parts of the two trace formulas (printed pp. 203–210); part (e) uses the term of an
induced representation that is not cuspidal, through an intertwining operator (p. 207).
Theorem III.5.1 uses the same identity (pp. 212–213). Their simple trace formula
(Deligne–Kazhdan) appears in Chapter I only, with the special places split in the extension
(Lemmas I.2.4 and I.2.5, pp. 13–14; §I.6.3, pp. 54–57). Henniart (*Induction automorphe globale
pour les corps de nombres*, Bull. Soc. Math. France 140 (2012), 1–17) obtains global automorphic
induction from the complete description of the image and the fibres of base change (1.5–1.6,
pp. 3–4), hence from Arthur–Clozel, Chapter III. Neither is a route here.

## R1. Stable descent with non-split special places

**Target.** Let `T` be a cuspidal class of `GL_r` over `E` with unitary central character,
stable under `σ` and supercuspidal at `w₀` and `w₀'`. Then `T` is a weak base change of a
cuspidal class `S` over `F` with unitary central character; the cuspidal classes of which
`T` is a weak base change are the `ℓ` twists `S ⊗ (κ^i ∘ det)`, `0 ≤ i < ℓ`, and these are
pairwise non-isomorphic (Arthur–Clozel, Theorem III.4.2(d), printed pp. 202–210, restricted).
The distinctness is used in the proof of Proposition 4.8: in the case of a single Mackey
character Harris counts `ℓ` distinct descents (Harris 1998, printed p. 203, with the argument
of Lemma 1.6, pp. 187–188). The unrestricted Library form is `CyclicStableDescentStatement`
(`Langlands/Automorphic/Unramified/CyclicTransferStatement.lean`), whose last two clauses are
the description of the fibre and the distinctness.

**Route.** The comparison of the twisted simple trace formula of `Res_{E/F} GL_r` with the
simple trace formula of `GL_r` over `F`, with the two places of the pair as the special places:
at `v₀'` a pair of matching cusp forms that sees the component of `T` at `w₀'`, and at `v₀` a
pair of matching functions supported in the regular elliptic set on which the twisted trace of
the component of `T` at `w₀` does not vanish.

1. Normalization. For a suitable real `t` the twist of `T` by `‖·‖_E^{it} ∘ det` is trivial on
   the split centre (`CuspidalPairPoles.IsTrivialOnSplitCentre`) and still stable under `σ`:
   this is `cuspidalGaloisStableSplitCentreTwist`
   (`Langlands/Automorphic/HeckeTwist/NormPowerArithmeticTransport.lean`). The twist is undone
   at the end: as `‖·‖_E = ‖·‖_F ∘ N_{E/F}` (`normComp_normPower`), a class of which the twisted
   class is a weak base change gives, after the twist by `‖·‖_F^{-it} ∘ det`, a class of which `T`
   is a weak base change (`heckeDeterminantTwist_isWeakBaseChangeOf`,
   `Langlands/Automorphic/Unramified/WeakBaseChangeSplitCentre.lean`).
2. Test functions at the pair. At `v₀` the family is that of the pairs `(φ, f)` with
   `IsEllipticNormTestPair` (`Langlands/BaseChange/EllipticTraceIdentityConstant.lean`): `φ` is
   supported in the `σ`-elliptic set, `f` in the regular elliptic set and in the elements whose
   determinant is a norm, and `φ`, `f` are concordant; every `φ` supported in the `σ`-elliptic
   set has such a partner (`exists_isEllipticNormTestPair`). `cyclicScalarPlaceTestChoice_elliptic`
   (`Langlands/TraceFormula/CyclicBaseChangeSplitCentreComparisonProducer.lean`) produces the
   choice `CyclicScalarPlaceTestChoice` for this family and a matched pair of cusp forms at
   `v₀'`. Its two premises are `TwistedTraceRegularNonvanishingStatement`, which the Library
   proves (`twistedTraceRegularNonvanishing`), and `TwistedSupercuspidalCuspFormMatchingStatement`
   (`Langlands/BaseChange/TwistedSupercuspidalCuspFormMatchingStatement.lean`): a `σ`-stable
   supercuspidal representation `τ` of `GL_n` of a cyclic extension of `p`-adic fields, with an
   intertwining operator `A`, has concordant cusp forms `φ`, `f` with `tr(τ(φ) ∘ A) ≠ 0`.
3. The comparison. `cyclicScalarSphericalTraceComparisonDischarge`
   (`Langlands/TraceFormula/CyclicScalarSphericalTraceComparisonDischarge.lean`) derives
   `CyclicScalarSphericalTraceComparisonAt` from the global matching, the fundamental lemma and
   the recovery of Euler constituents, for a `σ`-stable cuspidal realization that is trivial on
   the split centre, has an irreducible admissible component at the place, and has the test
   choice of step 2. The Library proves the three inputs: `generalLinearBaseChangeGlobalMatching`,
   `fundamentalLemma`, `cuspidalSpectralRigidity`. The twisted cuspidal sum over `E` is a
   positive constant times the cuspidal sum over `F`, the constant depending on the Haar
   measures only (`cyclicScalarFactoredSpectralComparison`). In
   `cyclicBaseChangeSplitCentreComparisonProducer`, which applies the comparison to a class that
   is already a weak base change, the weak base change relation is used only to obtain
   stability under `σ`. For the descent the stability is the hypothesis.
4. Separation. `HasCuspidalSphericalTraceComparison.to_heckeComparison`
   (`Langlands/TraceFormula/CuspidalSphericalTraceAssembly.lean`) passes to
   `HasCuspidalHeckeTraceComparison`, and the proved theorem `cuspidalHeckeTraceAssembly`
   (`Langlands/TraceFormula/CuspidalHeckeTraceAssembly.lean`), applied with the fibre theorem
   `cyclicCuspidalFiber` (which it uses, through `cyclicCuspidalFiberCardinality`, to embed the
   lower classes attached to one upper system into the norm-trivial twists of one of them),
   gives finitely many cuspidal classes `S_i` over `F` with unitary
   central character, of each of which `T` is a weak base change, and coefficients `a_i` such
   that the twisted trace of every pair `(φ, f)` of the family at `v₀` is
   `Σ_i a_i · tr S_{i,v₀}(f)`. The sum is not empty: some `φ` supported in the `σ`-elliptic set
   has a nonzero twisted trace for the intertwiner of the comparison
   (`twistedSupercuspidalEllipticNonvanishing`,
   `Langlands/BaseChange/TwistedSupercuspidalEllipticNonvanishing.lean`, applied through
   `exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace`), and it has a
   partner `f` by step 2.
5. The fibre, given one descent `S` from step 4, in three parts.
   1. *A class with the same weak lift is a twist.* If `T` is also a weak base change of `S'`,
      the spectral systems of `S` and `S'` have the same residue-degree powers
      (`CyclicStableDescentReduction.exists_sameResidueDegreePowers`,
      `Langlands/Automorphic/Unramified/CyclicStableDescentReductionProof.lean`), and
      `cyclicCuspidalFiber` (`Langlands/Automorphic/Unramified/CyclicCuspidalFiberProof.lean`;
      Arthur–Clozel, Theorem III.3.1, printed p. 201) gives a Hecke character `χ` of `F`
      trivial on the norms with `S' ≅ S ⊗ (χ ∘ det)`. This is the only implication that
      `cyclicCuspidalFiber` proves. By `HeckeCharacter.cyclicNormKernelCharacter`
      (`Langlands/Global/Arithmetic/CyclicNormKernelCharacterProof.lean`), `κ` has order `ℓ` and
      `χ = κ^i` for some `i < ℓ`.
   2. *A twist has the same weak lift.* Conversely, the twist of `S` by a character trivial
      on the norms has `T` as a weak base change: `cuspidalWeakBaseChangeNormTwist`
      (`Langlands/Automorphic/Unramified/CuspidalWeakBaseChangeNormTwistProof.lean`), proved for
      any finite extension. With part 1, the classes of which `T` is a weak base change are
      exactly the twists `S ⊗ (κ^i ∘ det)`, `i < ℓ`.
   3. *The twists are distinct.* Suppose `S ⊗ κ^i ≅ S ⊗ κ^j` with `i ≠ j`, `i, j < ℓ`. Then
      `S ≅ S ⊗ κ^k` with `k = i − j ≢ 0 mod ℓ`; as `ℓ` is prime, `κ^k` generates the group of
      powers of `κ`, so `S ≅ S ⊗ κ^i` for every `i`. Let `Σ` be a finite set of places of `F`
      containing the infinite places and the places where `E/F`, `S` or `T` ramifies. At
      `v ∉ Σ` with residue degree `f` in `E`, the Hecke matrix of `T` at each of the `ℓ/f` places
      above `v` is the `f`-th power of that of `S`, and the computation in the proof of
      Theorem III.3.1 (p. 201: `κ_v(ϖ_v)` is a root of unity of order `f`) gives the identity
      of partial Euler products
      `L^Σ(s, T ⊗ T^∨) = Π_{i<ℓ} L^Σ(s, (S ⊗ κ^i) ⊗ S^∨)`.
      By the self-twists, each of the `ℓ` factors on the right is `L^Σ(s, S ⊗ S^∨)`. By the
      results of Jacquet and Shalika recalled by Arthur–Clozel, III (2.2)–(2.3), printed
      pp. 199–200, the partial function of a pair of unitary cuspidal representations has at
      `s = 1` a simple pole when one is the contragredient of the other. So the right side has
      a pole of order `ℓ ≥ 2` at `s = 1`, and the left side, `T` being cuspidal and unitary, a
      simple pole: a contradiction. The argument uses only the pole order of a self-pair and
      the identity of Euler factors. The Library carries the same exclusion in another form:
      `CyclicStableDescentReduction.eq_one_of_selfTwist` (same module) derives it from
      `CyclicWeakBaseChangePairMultiplicityOver`, the count of equal constituent pairs of
      Arthur–Clozel, Lemma III.4.3 (p. 204), which the Library states
      (`CyclicWeakBaseChangePairMultiplicityStatement`,
      `Langlands/Automorphic/Unramified/CyclicWeakBaseChangePairMultiplicityStatement.lean`) and
      does not prove; R1 needs only its case where both data are the singleton of `S` and the
      weak lifts are the singleton of `T`.

   So the fibre and its distinctness hold for every descent, by the proved theorems of parts 1
   and 2 and the pole argument of part 3; none of them uses the special places.
6. The comparison theorems above are stated with both fields in one universe, the cyclic
   transfer statements with independent universes; the passage uses arithmetic transport of
   cuspidal classes (`Langlands/Automorphic/OperatorArithmeticTransportClasses.lean`).

**What is open.** `TwistedSupercuspidalCuspFormMatchingStatement` has no proof in the Library,
and neither has the distinctness of step 5, part 3: `eq_one_of_selfTwist` derives it from the
unproved `CyclicWeakBaseChangePairMultiplicityStatement`, and its route here is the pole
argument of that part, which needs the partial self-pair poles of Arthur–Clozel, III (2.2)–(2.3),
for unitary cuspidal classes. Every other input named in steps 1 to 6 is a proved theorem. The
Library reduces the matching:
`twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching`
(`Langlands/BaseChange/TwistedSupercuspidalCuspFormMatchingReduction.lean`) derives it from

- `SupercuspidalCoefficientEllipticMatchingStatement`, the matching on the elliptic set of
  cut-off coefficients of two supercuspidal representations whose characters are related,
  which the Library proves (`supercuspidalCoefficientEllipticMatching`,
  `Langlands/BaseChange/SupercuspidalCoefficientEllipticMatching.lean`), and
- `SigmaStableSupercuspidalDescentStatement`
  (`Langlands/BaseChange/SigmaStableSupercuspidalDescentStatement.lean`): a `σ`-stable
  supercuspidal representation of `GL_n(E_w)` is a `σ`-lift, with its character identity, of a
  supercuspidal representation of `GL_n(F_v)` (the supercuspidality below is not part of
  Arthur–Clozel's Theorem I.6.2(b); the paragraph on sources below derives it). That module
  states it and does not prove it;
  `sigmaStableSupercuspidalDescentReduction`
  (`Langlands/BaseChange/SigmaStableSupercuspidalDescentReduction.lean`) derives it from
  `CuspidalSigmaLiftExistenceStatement`.

So the open local input of R1 is the local descent of a `σ`-stable supercuspidal
representation, at the place `v₀'` that carries the cusp forms. At `v₀`, the place with regular
elliptic support, no local descent is used: the transfer there is `regularTransfer` and
`ellipticTransfer` (`Langlands/BaseChange/`).

**Difference from the descent with two split special places.**
`CyclicStableCuspidalDescentTraceIdentityStatement`
(`Langlands/TraceFormula/CyclicStableCuspidalDescentTraceIdentityStatement.lean`) follows
Arthur–Clozel §I.6.3: at a split place a function on `GL_r(E ⊗ F_v) = GL_r(F_v)^ℓ` matches the
convolution of its factors (Lemma I.2.5), so the matching of cusp forms is formal. At a place
with one place above it, the matching function of a coefficient of the supercuspidal
component is a cusp form of the twisted space attached to its `σ`-stable lift, and the
nonvanishing is that of a twisted character on the `σ`-elliptic set.

**Sources and what they do not cover.** The local descent is Arthur–Clozel, Theorem I.6.2(b)
(printed p. 51, the statement for tempered representations; proved in §I.6.2–I.6.3, pp. 51–57),
and the nonvanishing of the twisted character of a `σ`-discrete representation on the
`σ`-elliptic set is Lemma I.2.12 (p. 19). Theorem I.6.2(b) gives a *tempered* representation
`π` below; Lemma I.6.10 (pp. 62–64) goes the other way, from a supercuspidal representation
below to the one above. The supercuspidality of `π` that `SigmaStableSupercuspidalDescentStatement`
asserts is a further step, which in characteristic zero follows from Arthur–Clozel §I.6 as
follows. Twist `τ` by a power of `|det|` so that its central character is unitary; this keeps
`τ` `σ`-stable and supercuspidal, `τ` is then tempered, and Theorem I.6.2(b) gives a tempered
`π` lifting to `τ`.

1. *`π` is a discrete series.* A tempered `π` is induced, `π = ind_P(π_M)` with `π_M` a unitary
   discrete series of a Levi subgroup `M` (proof of Lemma I.6.4, p. 52). The lift of `π` is
   unique (p. 52, by Lemma I.6.3), and the reduction of §I.6.2 (pp. 52–53) shows that it is
   `ind_P(Π_M)`, `Π_M` the lift of `π_M`. If `M ≠ G`, the supercuspidal `τ` would be isomorphic to
   a representation parabolically induced from a proper Levi subgroup, which an irreducible
   supercuspidal representation is not. So `M = G`, and `π = St(ω, a)` for a unitary
   supercuspidal `ω` of `GL_{n/a}(F_v)` (Bernstein–Zelevinsky, as recalled on pp. 61–62).
2. *`π` is supercuspidal.* The contragredient `τ^∨` is the lift of `π^∨` (Proposition I.6.8 (i),
   p. 59), and Proposition I.6.9 (i) (pp. 60–61) gives
   `L(s, τ × τ^∨) = Π_η L(s, π × π^∨ ⊗ η)`, the product over the `ℓ` characters `η` of `F_v^×`
   trivial on the norms. Each factor is the inverse of a polynomial in `q^{-s}`, so the right
   side has every pole of each factor. For `η = 1` the factor is
   `Π_{k=0}^{a−1} L(s + k, ω × ω^∨)` (Jacquet–Piatetski-Shapiro–Shalika, as recalled in
   Henniart–Herb 2.5, Fact 2, p. 138), with poles at `s = 0, −1, …, 1 − a`. For the unitary
   supercuspidal `τ`, `L(s, τ × τ^∨)` has its poles at the `s` with `τ ⊗ |det|^s ≅ τ`, so its only
   real pole is `s = 0` (Henniart–Herb 2.5, Fact 1, p. 138). Hence `a = 1` and `π = ω`.

Twisting back gives the statement for `τ`. The same argument proves Henniart–Herb's
Proposition 5.5 (pp. 152–153) for automorphic induction. Henniart–Lemaire (*Changement de
base et induction automorphe pour `GL_n` en caractéristique non nulle*, Mém. Soc. Math.
France 124 (2011)) record the corresponding criterion for base change in positive
characteristic, II.4.12, Remarque (p. 97: a `σ`-discrete representation lifts a cuspidal one
exactly when it is induced from an irreducible cuspidal representation), and their
II.4.6 (2) (p. 88) is the descent of `σ`-discrete series there.

Henniart and Lemaire, in the same memoir, II.6.3–II.6.6 (pp. 119–123), make the comparison
over function fields for their own conditions: elliptic support and a combination of
coefficients of cuspidal representations
at a place on each side, the two places being allowed to differ; with their measures the
degree `ℓ` multiplies the twisted cuspidal sum (II.6.6, p. 123), and their application in
II.6.7 takes a split auxiliary place. No source read states the descent of a given `σ`-stable
cusp from a simple trace formula with non-split special places. Steps 3 and 4 follow the
pattern of §I.6.3 with the stated non-split local matching input.

## R2. Automorphic induction

**Target.** Let `T` be a cuspidal class of `GL_m` over `E` with unitary central character,
supercuspidal at `w₀` and `w₀'`, not stable under any nontrivial power of `σ`, whose conjugates
have pairwise non-isomorphic components at `w₀`. Then there is a cuspidal class `Π` of
`GL_{mℓ}` over `F` that is a weak automorphic induction of `T` (Arthur–Clozel, Lemma III.6.4,
printed pp. 215–218; for prime degree, Theorem III.4.2(e), restricted). The unrestricted
Library form is `CyclicRegularInductionStatement`. The hypothesis on the conjugates at `w₀`
cannot be removed on this route: without it the local induction at `v₀` is not supercuspidal
(it is a `κ`-stable representation induced from a proper parabolic subgroup), no cusp form on
`GL_{mℓ}(F_{v₀})` matches a coefficient of the component of `T`, and a simple trace formula of
`GL_{mℓ}` over `F` does not see `Π` through that place. The form of the hypothesis is the one of
`CyclicWeakInductionSupercuspidalStatement`.

### Routes examined and not taken

- *The base-change comparison.* A simple twisted trace formula of `Res_{E/F} GL_{mℓ}` contains
  cuspidal representations only. The base change of the induction of `T` is the isobaric sum
  of the conjugates of `T`, which is not cuspidal; Arthur and Clozel reach it through the
  term of that induced representation in the discrete part (p. 207). This needs the invariant
  trace formula.
- *The converse theorem.* It would need the base change to `E` of every cuspidal class of the
  smaller general linear groups over `F`, in order to define the L-functions of pairs of `Π`.
- *A division algebra ramified at the pair* (Kazhdan, *On lifting*, Lie group representations
  II, Lecture Notes in Math. 1041 (1984); Henniart's first proof, recalled in Henniart–Herb,
  1.8, printed p. 134). Both groups are anisotropic modulo the centre and no cusp form is
  needed, but the route needs the global Jacquet–Langlands correspondence twice, and the
  supercuspidality of the transferred component must be known beforehand. It is heavier than
  the route taken and gives no more.
- *Unit elements only at the inert places, the rest by L-functions.* A comparison that has
  the fundamental lemma only for the unit elements determines the components of `Π` at the
  places of `F` that split in `E`, and says of those at the inert places only that they are
  unramified and stable under the twist by `κ`. Weak induction asks for the Euler factors at
  the inert places also, and the separation of the route starts from the equality of the full
  characters of the spherical Hecke algebras there (Henniart–Herb, 8.13, p. 179). Partial
  L-functions of pairs do not supply the missing identification: the equality of the orders
  of the poles at `s = 1` of two products of such functions does not identify the Satake
  parameters at the inert places. The fundamental lemma is therefore used for the whole
  spherical Hecke algebra (K2).

### The route: the comparison of Henniart and Herb

Henniart and Herb (*Automorphic induction for `GL(n)` (over local nonarchimedean fields)*,
Duke Math. J. 78 (1995), 131–192) compare, for `H = Res_{E/F} GL_m` embedded in `G = GL_{mℓ}`,
the simple trace formula of `H` with the simple trace formula of `G` weighted by `κ ∘ det`:
for matching `f` on `H(𝔸_F)` and `φ` on `G(𝔸_F)`,

`Σ_τ tr τ(f) = ℓ · Σ_π tr(π(φ) ∘ A_κ)`,

the sums over the cuspidal representations `τ` of `H` and the cuspidal representations `π` of
`G` with `π ≅ π ⊗ κ`, with the central characters of 7.6, where `A_κ` is multiplication by
`κ ∘ det` on cusp forms (7.7, pp. 167–168). Both sides are simple trace formulas in the sense
of Deligne and Kazhdan: only cuspidal representations occur, and only classes of elements of
`H(F)` that are elliptic regular in `G(F)` occur on the geometric sides. No discrete part of a
trace formula is compared; this is why the route is admissible under the restriction of this
note. Henniart and Herb state the comparison for their own special places: a place `v₁` with
a combination of coefficients of supercuspidal representations and a place `v₂` with regular
elliptic support, and "we assume that `v₁` and `v₂` are inert and unramified in `E`" (7.7,
p. 167). The route applies it at the pair `v₀`, `v₀'`, which may be ramified; K1 and K6 say what
changes.

The blocks, in dependency order, with their sources (pages of Henniart–Herb are printed pages)
and what the Library holds for each.

- **K1. The simple trace formula weighted by a character.** Fix a unitary character `χ` of
  the centre `Z(𝔸_F)` of `G(𝔸_F)`, trivial on `Z(F)`, and put `χ' = χ · κ^{mℓ(ℓ−1)/2}` (7.6,
  pp. 166–167). The test functions `f_v` on `H(F_v)` transform by the inverse character under
  `Z(F_v)`, a subgroup of the centre of `H(F_v)`: `f_v(z h) = χ_v(z)⁻¹ f_v(h)` (7.1 and 7.2 (i),
  p. 162; the central character is fixed on the centre of `G` only, remark after Lemma 7.2,
  p. 163); those on `G(F_v)` satisfy `φ_v(z g) = χ'_v(z)⁻¹ φ_v(g)` (7.3 (i), p. 163), and the
  automorphic forms transform by `χ` and `χ'`. The conditions are: at one place a finite linear
  combination of matrix coefficients of supercuspidal representations, and at another place
  support in the regular elliptic elements whose image in the projective group
  (`PGL(m, E_v)`, resp. `PGL(n, F_v)`) is strongly regular (7.2 (iv), (v), p. 162; 7.3 (iv),
  (v), pp. 163–164). Then the trace of `R(φ) ∘ A_κ` on cusp forms with
  central character `χ'` is `Σ_γ vol · ∫ κ(det g) φ(g⁻¹ γ g) dg` over the elliptic regular
  classes; the kernel is `K(x, y) κ(det y)`, and a class contributes zero unless `κ` is trivial
  on its centralizer (Lemma 7.3, pp. 163–165; for `H`, Lemma 7.2, p. 163). Neither lemma uses
  that the two places are unramified. The strong regularity in the projective groups makes
  each rational class count once modulo the centre; Henniart and Herb remark that asking it in
  the projective rather than in the linear group is convenient and not necessary (p. 163).
  Henniart–Lemaire (*Formules de caractères pour l'induction automorphe*, J. reine angew.
  Math. 645 (2010), 41–84) put both conditions at one place and drop strong regularity: a
  class `γ` (the sum runs over the classes modulo translation by the centre `Z = F^×`) then
  carries, on each side, a coefficient equal to the reciprocal of the finite number of central
  translates `zγ`, `z ∈ Z`, that are conjugate to `γ` (in `H`, resp. in `G`), and the elements
  `σ'γ = zγ`, `σ' ≠ 1` in the Galois group, compensate exactly the difference of the two
  coefficients (§4.3–4.4, pp. 71–73; remark of §4.6, p. 74).
  The Library proves the unweighted formulas `generalLinearSimpleTraceFormula` and
  `generalLinearSimpleTwistedTraceFormula` and the abstract formula
  `abstractSimpleTwistedTraceFormula`, whose twist is an automorphism and carries no character.
  The operator of multiplication by the inverse of a finite-order character of the determinant
  on the split-centre quotient is in
  `Langlands/TraceFormula/AdelicGLCharacterTwistOperator.lean`. The route needs the weighted
  abstract formula and its instance for `GL_N`; the Library has neither, and has no orbital
  integral weighted by a character.
- **K2. Transfer factors and matching.** The factor `Δ = Δ¹ Δ²` with
  `Δ¹ = |D_G|^{1/2} / |D_H|^{1/2}` and `Δ²(γ) = κ(e₀ Δ̃(γ))`, `Δ̃(γ) = ∏_{i<j} r(σ^i γ, σ^j γ)`
  the product of resultants (3.2–3.3, pp. 139–140). `φ` on `G` and `f` on `H` match when
  `Δ(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)` for `γ` in `H` regular in `G`, with one Haar measure on the
  common centralizer (3.6 and its Remark 1, p. 141); globally 7.5 (p. 166), with central
  characters 7.6 (pp. 166–167), and the product formula for the global factor is Lemma 7.4
  (pp. 165–166). The `κ`-orbital integral satisfies
  `Λ^G_κ(φ, x⁻¹ γ x) = κ(x)⁻¹ Λ^G_κ(φ, γ)` (3.6, Remark 2, p. 141). Hence a function `f` that
  has a matching `φ` satisfies

  `Λ^H(f, x⁻¹ γ x) = Δ(x⁻¹ γ x) Δ(γ)⁻¹ κ(x)⁻¹ Λ^H(f, γ)`

  for `x` in `G` and `γ`, `x⁻¹ γ x` in `H` regular in `G`. Theorem 3.8 (p. 142): (i) every `φ`
  supported in the regular set of `G` has a matching `f` supported in the elements of `H`
  regular in `G`; (ii) conversely such an `f` has a matching `φ` supported in the regular set
  *if it satisfies the displayed condition*. Regular support alone gives no converse: a
  regular elliptic class of `G` meets `H` in the `ℓ` classes of the conjugates `σ^i γ` (3.10,
  p. 144), and a function concentrated near one of them fails the condition. For `x` in the
  normalizer of `H` the condition says that the orbital integrals of `f` are invariant under
  the Galois group (4.4, Remark 2, p. 149). Henniart and Herb refer to a paper of Herb for
  the proof of Theorem 3.8 in characteristic zero; when `κ` is unramified the transfer (i)
  holds for all `φ` (p. 142). At a place of `F` that splits in `E`, and at the complex places,
  matching is by the constant term along the Levi subgroup `GL_m^ℓ` (7.7, p. 169; 7.8,
  pp. 171–172, with a lemma on the transfer factors). At a place inert and unramified, the
  matching of the spherical Hecke algebras is the fundamental lemma for `κ`-orbital integrals
  (Henniart–Herb, Theorem 7.8, pp. 169–172): `Δ(γ) · Λ^G_κ(φ, γ) = Λ^H(b φ, γ)` for `φ` in the
  spherical Hecke algebra of `G` and `γ` in `H` regular in `G`, where `b` is the homomorphism of
  Hecke algebras given on the Satake transforms by `X_{jℓ+k} ↦ ζ^k Y_{j+1}^{1/ℓ}`, `ζ` a
  primitive `ℓ`-th root of unity. It is the theorem of Waldspurger (*Sur les intégrales
  orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canad. J. Math. 43
  (1991), 852–896; statement in the Introduction, p. 852, transfer factor in II.4) when the
  algebra `F(γ)` is a product of tamely ramified extensions, which always holds when the
  residue characteristic is larger than `n = mℓ`; Henniart and Lemaire (2010, §5.1,
  pp. 79–80) remove the restriction. The global comparison uses it at almost all places only,
  so Waldspurger's case suffices. The Library's `fundamentalLemma` is the one of base change
  and does not give it. This lemma is an input of the route that nothing above replaces: it
  is needed for the whole spherical Hecke algebra, because weak induction asks for the Euler
  factors at the inert places also. Its proof by Waldspurger, by recurrence formulas for
  germs of orbital integrals of functions bi-invariant under an Iwahori subgroup, is the
  longest single argument on the route.
- **K3. An explicit matched pair at an auxiliary place.** At a place `v₁` inert and
  unramified, Henniart–Herb, Theorem 7.9 (p. 172; proof in the Appendix, pp. 185–189), gives
  matching functions `φ_{v₁}` on `G` and `f_{v₁}` on `H`, with the central characters `χ'_{v₁}` and
  `χ_{v₁}`, each a *finite linear combination* of matrix coefficients of supercuspidal
  representations, supported in the elliptic regular set, with orbital integrals not
  identically zero. Neither is a coefficient of one representation: the functions are sums,
  over a finite group of characters, of twisted coefficients of representations compactly
  induced from explicit characters, and the sum is what cuts the support down to the elliptic
  regular set (A.3, pp. 188–189). The conjugacy input is Carayol, *Représentations cuspidales
  du groupe linéaire*, Ann. Sci. École Norm. Sup. 17 (1984), Proposition 3.4 (p. 201), used in
  A.5 (p. 189). Henniart–Lemaire (2010, 4.7, p. 75) replace the pair by functions of their
  own. This block serves K4 only.
- **K4. Local automorphic induction with its character identity.** For a cyclic extension of
  `p`-adic fields, ramified or not, and a discrete series `τ₀` of `H`, there is a `κ`-stable
  representation `π₀` of `G` with `tr(π₀(φ) ∘ A) = c · tr τ₀(f)` for all matching `f`, `φ`
  supported in the regular set, `c ≠ 0` (Henniart–Herb, Theorem 8.1(A)(i), p. 173; proof
  8.2–8.13, pp. 173–179). The proof is global. Realize the local extension as the completion
  at a place `v₀` of a cyclic extension of number fields in which auxiliary places `v₁`, `v₂`
  are inert and unramified. At `v₀` take a pseudo-coefficient of `τ₀` (Kazhdan), which has a
  nonzero orbital integral at some elliptic regular element (8.3, p. 174); at `v₁` the pair of
  K3; choose a global `γ ∈ H(F) = GL_m(E)` close to chosen elliptic regular elements at `v₀`,
  `v₁`, `v₂` (8.4, p. 174), and at the other places of the finite set functions supported near `γ`,
  satisfying the condition of Theorem 3.8(ii), with positive orbital integral at `γ` (8.5–8.6,
  pp. 174–175). The geometric side is then the single term of `γ` and is not zero, so some
  cuspidal `τ` has `tr τ_v(f_v) ≠ 0` at every place; its component at `v₀` is `τ₀`, and its
  component at `v₁` is one of the finitely many representations that `f_{v₁}` does not
  annihilate (8.7, p. 175). The global cusp is thus *selected by the test functions*, and the
  nonvanishing of its local traces at all places of the finite set holds by this selection.
  The comparison is then separated (8.10; Lemmas 8.11 and 8.13 by the pole of the partial
  L-function of a pair, pp. 177–179), the constant does not depend on the pair at `v₀`, and
  `c ≠ 0` by varying the factor at `v₀` alone (8.12, p. 178). For generic unitary
  representations the lift follows from the lifts of discrete series by parabolic induction
  (Proposition 4.5(b), p. 149; Lemmas 4.6.1 and 4.6.2 and Proposition 4.6, p. 150;
  Theorem 5.6, p. 153, for which K6, item 5, checks Galois regularity). The
  Library proves the globalization of a cyclic extension of local fields
  (`cyclicFieldGlobalization`, `Langlands/TraceFormula/CyclicFieldGlobalizationProof.lean`)
  and of supercuspidal representations (`generalLinearSupercuspidalGlobalization`,
  `Langlands/TraceFormula/GeneralLinearSupercuspidalGlobalizationProof.lean`; with actual
  spectral presentations, `prescribedSupercuspidalsInCuspidalPresentation`,
  `Langlands/BaseChange/PrescribedSupercuspidalsInCuspidalPresentation.lean`, under the
  premises named there), and has the interface `IsCyclicLocalInductionOf`
  (`Langlands/BaseChange/CyclicLocalInduction.lean`); it has no character identity for
  induction.
- **K5. Matching cusp forms for the given component.** Let `τ₀` be a supercuspidal
  representation of `H = GL_m(E_w)` with central character `ω_τ` whose conjugates are pairwise
  non-isomorphic, and `π₀` its `κ`-lift (K4), with the operator `A ∈ Iso(κπ₀, π₀)`, that is
  `A ∘ κ(det g) π₀(g) = π₀(g) ∘ A` for `g ∈ G`. This direction gives the covariance
  `Θ^A_{π₀}(x⁻¹ γ x) = κ(x) Θ^A_{π₀}(γ)` used in item 4 (Henniart–Herb 3.9, p. 143;
  Henniart–Lemaire, *Intégrales orbitales tordues sur `GL(n, F)` et corps locaux proches :
  applications*, Canad. J. Math. 58 (2006), 1229–1267, §4.2, p. 1252); the intertwining
  relation displayed in Henniart–Herb 3.7 (p. 141), `A π(g) = κ(g) π(g) A`, is written in the
  opposite direction and gives the inverse covariance. The central character of `π₀` is
  `κ^{mℓ(ℓ−1)/2} · ω_τ|_{F_v^×}` (Proposition 4.5(a), p. 149). `π₀` is supercuspidal:
  apply the proved theorem `cyclicWeakInductionSupercuspidal` to the globalization of K4
  (Henniart–Herb, Proposition 5.5, pp. 152–153, is the local statement). The matched cusp
  forms are obtained as follows.
  1. *The functions.* Fix an invariant inner product `⟨ , ⟩` on the space of `π₀` (its central
     character is unitary), normalize `A` to be unitary (`A*A` commutes with `π₀`, so it is a
     positive scalar), let `d` be the formal degree of `π₀` for the measure `dg/dz` on `Z\G` of
     item 3, and put `ψ(g) = ⟨π₀(g) A u, u⟩` and `φ(g) = d · conj(ψ(g))` for a unit vector `u`.
     `φ` is smooth, compactly supported modulo `Z`, and transforms under the centre by the
     inverse of the central character of `π₀`. Schur's orthogonality relations,
     `∫_{Z\G} ⟨π₀(g) a, b⟩ conj⟨π₀(g) a', b'⟩ dg/dz = d⁻¹ ⟨a, a'⟩ conj⟨b, b'⟩`, and the unitarity of
     `A` give `tr(π₀(φ) ∘ A) = Σ_k ⟨A e_k, A u⟩ conj⟨e_k, u⟩ = ‖u‖² = 1` for an orthonormal basis
     `(e_k)`, and `π₁(φ) = 0` for every irreducible `π₁ ≇ π₀` with that central character.
     `f_i(h) = d_i · conj⟨τ₀^{σ^i}(h) u_i, u_i⟩`, with `u_i` a unit vector and `d_i` the formal
     degree of `τ₀^{σ^i}` for the measure `dh/dz` on `Z\H` (its coefficients are square-integrable
     modulo `Z`, since `E_w^×/Z` is compact), is the coefficient of `τ₀^{σ^i}` with trace one, in
     the same way. The traces are taken modulo the group `Z` of item 3.
  2. *Off the elliptic set.* The `κ`-orbital integrals of `φ` vanish at the regular
     non-elliptic elements: such a `γ` lies in a proper Levi subgroup `M` of a parabolic
     subgroup `P = MN`; by the Iwasawa decomposition and a change of variables in `N` that the
     regularity of `γ` allows, the integral is an integral over `N` followed by integrals over
     `M` and a compact subgroup; `κ ∘ det` is trivial on `N`, and the integrals over `N` of the
     translates of a coefficient of a supercuspidal representation vanish.
     The same holds for the `f_i` with trivial weight (Deligne–Kazhdan–Vignéras, cited in
     item 4, p. 37).
  3. *Quotients and measures.* Let `Z = F_v^×` be the centre of `G`; it lies in the centre
     `E_w^×` of `H`, with compact quotient. Henniart and Herb integrate over `T_γ\G` and `T_γ\H`,
     where `T_γ` is the centralizer of `γ`, the same torus in `G` and in `H` since `γ` is regular
     in `G`, with one Haar measure `dt` on `T_γ` (3.4–3.6, pp. 140–141):
     `Λ^G_κ(φ, γ) = ∫_{T_γ\G} κ(det g) φ(g⁻¹ γ g) dg/dt` and `Λ^H(f, γ) = ∫_{T_γ\H} f(h⁻¹ γ h) dh/dt`;
     the matching of K2 is stated with these. Henniart and Lemaire (2006) integrate at an
     elliptic element over `Z\G`, `O^G_κ(φ, γ) = ∫_{Z\G} κ(det g) φ(g⁻¹ γ g) dg/dz` (§1.4,
     p. 1236; §4.2, p. 1252), with the
     same measure on `Z\G` as the one that defines the traces `tr(π(φ) ∘ A)`,
     `π(φ) = ∫_{Z\G} φ(g) π(g) dg/dz` (p. 1231). On `H` the same group `Z` is used:
     `O^H(f, γ) = ∫_{Z\H} f(h⁻¹ γ h) dh/dz` and `τ(f) = ∫_{Z\H} f(h) τ(h) dh/dz`. This is the
     normalization of the global comparison, in which the functions on `H` transform under
     `Z(F_v)` only (K1), and of the definition of `κ`-lifts by Henniart and Lemaire (2010, 2.6,
     Remarque, p. 50). For `γ` elliptic, `T_γ/Z` is compact and `κ ∘ det` is trivial on `T_γ` (the
     determinant of an element of `T_γ ⊂ H` is a norm from `E_w`), so
     `O^G_κ(φ, γ) = vol(Z\T_γ) · Λ^G_κ(φ, γ)` and `O^H(f, γ) = vol(Z\T_γ) · Λ^H(f, γ)`, with the same
     volume, computed with `dt` and `dz`.
  4. *Elliptic orbital integrals of the functions.* For `γ` elliptic and regular in `G`,
     `O^G_κ(φ, γ) = conj(Θ^A_{π₀}(γ))`, where `Θ^A_{π₀}` is the function on the regular set that
     represents the twisted character `h ↦ tr(π₀(h) ∘ A)` (Henniart–Herb 3.9, p. 143). This is
     the elliptic coefficient formula of Deligne, Kazhdan and Vignéras (*Représentations des
     algèbres centrales simples `p`-adiques*, in *Représentations des groupes réductifs sur un
     corps local*, Hermann, 1984, Introduction §g, formula (a), printed pp. 36–37) with the
     weight `κ ∘ det` and the operator `A`, and it is proved by their argument, smearing and
     Schur's relations, which the Library carries out without the weight
     (`generalLinearSupercuspidalCoefficientOrbital`,
     `Langlands/JacquetLanglands/GeneralLinearSupercuspidalCoefficientOrbitalProof.lean`). All
     integrals are over `Z\G` with the measure of item 3; `κ ∘ det` is trivial on `Z`
     (`det z = z^{mℓ}` and `κ^ℓ = 1`), so `κ(det x)` is a function on `Z\G`.

     (a) *The weight.* `A ∘ κ(det x) π₀(x) = π₀(x) ∘ A` gives `π₀(x) A π₀(x)⁻¹ = κ(det x) A`. For
     a test function `h` (smooth, compactly supported modulo `Z`, transforming under `Z` by the
     inverse of the central character) and `h^x(g) = h(x⁻¹ g x)`, `π₀(h^x) = π₀(x) π₀(h) π₀(x)⁻¹`,
     hence `π₀(x) π₀(h) A π₀(x)⁻¹ = κ(det x) π₀(h^x) A`.

     (b) *Smearing.* Schur's relations of item 1, applied to the operator `π₀(h) ∘ A` of finite
     rank, give `tr(π₀(h) ∘ A) = d ∫_{Z\G} ⟨π₀(x) π₀(h) A π₀(x)⁻¹ u, u⟩ dx/dz`, and by (a)
     `tr(π₀(h) ∘ A) = d ∫_{Z\G} κ(det x) ∫_{Z\G} h(g) ψ(x g x⁻¹) dg/dz dx/dz`.

     (c) *Exchange of the integrals.* Near an elliptic regular `γ` there are an open
     neighbourhood `U` and a compact set `C` in `Z\G` such that for `t ∈ U` the function
     `x ↦ ψ(x⁻¹ t x)` on `Z\G` is supported in `C` and equal to the function for `γ`: the Library
     proves this for the inverse coefficients `g ↦ ℓ(π(g⁻¹) v)` of a supercuspidal
     representation `π` of `GL_n` (`exists_open_eq_orbitCoefficient`,
     `Langlands/JacquetLanglands/EllipticCoefficientLocalSupport.lean`), and
     `conj(ψ(g)) = ⟨π₀(g⁻¹) u, A u⟩` is one (vector `u`, functional `⟨ · , A u⟩`); after `x ↦ x⁻¹`
     the same holds for `x ↦ ψ(x t x⁻¹)`. The weight `κ(det x)` does not depend on `t`. For `h`
     supported in `ZU` the double integral of (b) is therefore absolutely convergent, and
     `tr(π₀(h) ∘ A) = ∫_{Z\G} h(g) · d ∫_{Z\G} κ(det x) ψ(x g x⁻¹) dx/dz dg/dz`.

     (d) *The formula.* So on the elliptic regular set
     `Θ^A_{π₀}(γ) = d ∫_{Z\G} κ(det x) ψ(x γ x⁻¹) dx/dz = d ∫_{Z\G} κ(det x)⁻¹ ψ(x⁻¹ γ x) dx/dz`, and,
     `κ` being unitary,
     `O^G_κ(φ, γ) = d ∫_{Z\G} κ(det x) conj(ψ(x⁻¹ γ x)) dx/dz = conj(Θ^A_{π₀}(γ))`.
     The formula has the covariances `Λ^G_κ(φ, x⁻¹ γ x) = κ(x)⁻¹ Λ^G_κ(φ, γ)` and
     `Θ^A_{π₀}(x⁻¹ γ x) = κ(x) Θ^A_{π₀}(γ)` (Henniart–Lemaire 2006, p. 1252; Henniart–Herb, 3.6
     Remark 2 and 3.9, pp. 141–142), the latter also visible on (d). With `κ` trivial, on
     `H = GL_m(E_w)`, the Library's theorem gives `O^H(f_i, γ) = conj(Θ_{τ₀^{σ^i}}(γ))` on the
     elliptic set: it is stated modulo the centre `E_w^×` of `H` (the coefficient
     `h ↦ ⟨τ(h⁻¹) u, u⟩ = conj⟨τ(h) u, u⟩` there, with the character at `γ⁻¹`, which is
     `conj(Θ_τ(γ))` for unitary `τ`), and passing to the subgroup `Z` multiplies the orbital
     integral by `vol(Z\E_w^×)` and divides the formal degree by the same factor, so the two
     changes cancel in `O^H(f_i, γ)`.
     Henniart–Lemaire 2006, Corollaire 4.2.4 (p. 1254) and p. 1255, state the twisted formula
     for pseudo-coefficients; it is not used here, since its proof in characteristic zero
     (§4.3, pp. 1255–1256) applies Arthur's expansion of orbital integrals (*On the Fourier
     transforms of weighted orbital integrals*, J. reine angew. Math. 452 (1994), 163–217,
     Theorem 4.1), which Arthur proves with the invariant local trace formula (§5, Theorem 5.1,
     pp. 186–187; §6, pp. 193–194).
  5. *The character identity on the elliptic set.* Henniart–Herb, 3.11, Remark 2 (p. 145):
     for `γ` in `H` elliptic and regular in `G`,
     `|D_G(γ)|^{1/2} Θ^κ_{π₀}(γ) = c · Δ²(γ) |D_H(γ)|^{1/2} Σ_i Θ_{τ₀}(σ^i γ)`, with the constant
     `c` of K4 (the passage from the identity of distributions on the regular set uses
     Lemma 4.3, pp. 148–149; the constant does not depend on the Haar measures, Henniart–Lemaire
     2010, 2.6, p. 50). Taking complex conjugates, with `|Δ²| = 1` and
     `Δ¹ = |D_G|^{1/2} / |D_H|^{1/2}`, item 4 gives `Δ(γ) O^G_κ(φ, γ) = c̄ · Σ_i O^H(f_i, γ)` on
     the elliptic set, and dividing by the common volume `vol(Z\T_γ)` of item 3 gives
     `Δ(γ) Λ^G_κ(φ, γ) = c̄ · Σ_i Λ^H(f_i, γ)`, the matching relation with the measures of
     Henniart and Herb. An element of `H` regular in `G` is elliptic in `H` exactly when it is
     elliptic in `G` (3.10, p. 144), so at the other elements both sides vanish by item 2.

  So `φ` and `f = c̄ · Σ_i f_i` match, both are cusp forms, `tr(π₀(φ) ∘ A) = 1` and
  `tr τ₀(f) = c̄ ≠ 0`, the traces taken modulo `Z` (`τ₀(f_i) = 0` for `i ≠ 0` by the relations of
  Schur, the conjugates being pairwise non-isomorphic).
- **K6. Induction of the given class.** The hypotheses on `T` supply no place at which `T`
  has a component of the auxiliary type of K3: the cusp forms at a special place are the
  pair of K5 for the component of `T` itself. The comparison is applied over `E/F` with the
  following test functions, and for each place the trace of the component of `T` must be
  nonzero; unlike in K4, the cusp is given and nothing is selected.
  1. At `v₀`, where the conjugates of the component of `T` are pairwise non-isomorphic: the
     pair of K5. `v₀` may be ramified in `E`; K1, K4 and K5 do not use that it is unramified.
  2. At `v₀'`: functions with strongly regular elliptic support, chosen on the side of `G`.
     Let `Θ` be the character of the supercuspidal component `ρ = T_{w₀'}`, so that
     `γ ↦ Θ(σ^i γ)` is the character of the conjugate `ρ^{σ^i} = ρ ∘ σ^i`. Let `f₀` be the
     coefficient of `ρ` with trace one (K5, item 1, with `κ` trivial). By the Weyl integration
     formula (with Harish-Chandra's local integrability of characters), the vanishing of the
     orbital integrals of `f₀` off the elliptic set (K5, item 2) and `O^H(f₀, γ) = conj(Θ(γ))`
     on it (K5, item 4), `tr ρ^{σ^i}(f₀)` is the integral of `Θ(σ^i γ) conj(Θ(γ))` over the
     elliptic tori modulo `Z`, with the positive weights `|D_H|`, the inverse orders of the Weyl
     groups and the inverse volumes. By Schur's relations it is `1` if `ρ^{σ^i} ≅ ρ` and `0`
     otherwise. Summing over `i`, the function `γ ↦ Σ_i Θ(σ^i γ)` has a nonzero pairing with
     `Θ` on the elliptic regular set, so it is a nonzero locally constant function on that
     open set. The elements of `H` that are elliptic
     in `G` and whose image in `PGL(n, F_{v₀'})` is strongly regular form a dense open subset of
     it (the excluded elements satisfy one of finitely many nontrivial analytic conditions), so
     some such `δ` has `Σ_i Θ(σ^i δ) ≠ 0`. Take for `φ` the average against the central
     character of the characteristic function of a small compact open neighbourhood of `δ` in
     `G`: it is supported in elliptic regular elements whose image in `PGL(n, F_{v₀'})` is
     strongly regular, and its `κ`-orbital integrals vanish away from the classes that meet the
     neighbourhood and are positive at the elements of the neighbourhood (`κ ∘ det` is trivial
     near `1` and on centralizers that contain a copy of `E_{w₀'}`). Henniart and Herb show, by
     the technique of Theorem 3.8 (i), that such a `φ` has a matching `f` supported in the
     elliptic regular elements of `H` whose image in `PGL(m, E_{w₀'})` is strongly regular (7.7,
     pp. 168–169). The orbital integrals of `f` are invariant under the Galois group (4.4,
     Remark 2, p. 149) and, for a small neighbourhood, vanish away from the classes near the
     `σ^i δ`, where `Θ` and the transfer factor are constant; by the Weyl integration formula
     `tr T_{w₀'}(f)` is a nonzero multiple of `Σ_i Θ(σ^i δ)`.
  3. At the places that split in `E` and at the complex places: `φ` arbitrary and `f` its
     constant term (7.7, p. 169; 7.8, pp. 171–172); the trace of the component of `T` on `f`
     is the trace of an induced representation on `φ`, nonzero for suitable `φ`.
  4. Outside a finite set: spherical functions matched by the fundamental lemma (K2).
  5. At the remaining places `v`, which do not split, where `T`, `κ` or `E` is ramified or
     the residue characteristic is small: matching functions with regular support and
     `tr T_v(f_v) ≠ 0`, obtained from a `κ_v`-lift `π_v` of `T_v`. For `γ` in `H` regular in `G`,
     the elements of `H` conjugate to `γ` in `G` are, up to conjugacy in `H`, obtained by applying
     elements of the Galois group independently to the irreducible factors over `E_w` of the
     minimal polynomial of `γ` (3.10, p. 144); a lift is characterized by the identity of
     Proposition 3.11 (pp. 144–145) between the twisted character of `π_v` at `γ` and the sum of
     the character of `T_v` over this weighted orbit, with the transfer factors and the values
     of `κ`. The sum over the diagonal Galois orbit is only its elliptic case (3.11, Remark 2).
     Some `φ_v` supported in the regular set has `tr(π_v(φ_v) ∘ A) ≠ 0`, the twisted character not
     vanishing identically there; Theorem 3.8 (i), which holds for every cyclic extension, gives
     a matching `f_v`, and `tr T_v(f_v) = c⁻¹ · tr(π_v(φ_v) ∘ A) ≠ 0` by the definition of a lift
     (Henniart–Lemaire 2010, 2.6, p. 50). Henniart and Lemaire make this choice in their global
     argument: a component with a `κ`-lift whose twisted character does not vanish identically
     on the regular set of `G` has a weighted orbit of its character that does not vanish
     identically on the elements of `H` regular in `G`, and matching functions with regular
     support then have a nonzero trace (4.10, printed p. 77). The lift exists: by Tadić's
     classification every irreducible generic unitary representation of `GL_m(E_w)` has
     `Gal(E_w/F_v)`-regular segments, and so it has a `κ`-lift, generic and unitary, by
     Henniart–Herb, Theorem 5.6 (p. 153) (Henniart–Lemaire 2010, 2.9, printed p. 53). The
     regularity criterion can be seen directly on the segments, as follows. Regularity in the
     sense of 2.4 (p. 137) asks that no segment of `T_v` be linked to a Galois conjugate of
     another of its segments. `T_v` is generic and unitary, so `T_v = I(η_1 ν^{s_1} × ⋯ × η_r ν^{s_r})` with `η_j`
     square-integrable and `s_j ∈ ]−1/2, 1/2[` (Henniart–Herb 2.3, Lemma, p. 137, after
     Bernstein; Zelevinsky, Theorem 9.7, and Tadić, Theorem D, as applied by Henniart, *Une
     preuve simple des conjectures de Langlands pour `GL(n)` sur un corps p-adique*, Invent.
     Math. 139 (2000), Appendix A.2, p. 453). The segment of `η_j ν^{s_j}` has real centre `s_j`
     (the exponent of the middle of the segment, a unitary supercuspidal base twisted
     symmetrically), and a Galois conjugate of a segment has the same centre. Two linked
     segments lie on one line `ρ ν^ℤ`; ordered by their starting points, neither contains the
     other, so their starting points and their end points differ by positive integers in the
     same direction, and their centres differ by at least `1`. Since `|s_j − s_k| < 1`, no segment
     of `T_v` is linked to a conjugate of another, and `T_v` is Galois-regular. Theorem 5.6 then
     gives the lift `I(π_1 × ⋯ × π_r)`, with `π_j` the `κ`-lift of `η_j ν^{s_j}`: the twist by
     `ν^{s_j}` (Proposition 4.5 (b), p. 149) of the lift of the discrete series `η_j` (K4; Theorem
     8.1 (A) holds for every discrete series). Galois regularity is a condition on the
     segments of `T_v` and holds even when `T_v` is isomorphic to some of its Galois conjugates;
     it is distinct from the condition of K5 at `v₀`, that the Galois conjugates of the
     supercuspidal component be pairwise non-isomorphic, which makes the lift supercuspidal
     and is not available at these places. So K4 is needed for every discrete series, with
     Kazhdan's pseudo-coefficients, and not for supercuspidal representations only: the
     hypotheses of R2 do not control `T` at these places.
  6. Rational classes. The global transfer factor is trivial on rational elements
     (Lemma 7.4, pp. 165–166); a rational elliptic regular class of `G` meets `H(F)` in the
     `ℓ` classes of the conjugates (7.7, pp. 167–168), which gives the factor `ℓ`. At `v₀'` the
     two functions of item 2 have the supports of 7.2 (v) and 7.3 (v), strongly regular in the
     two projective groups, and at `v₀` the two functions of K5 are finite linear combinations
     of coefficients of supercuspidal representations, as in 7.2 (iv) and 7.3 (iv); so each
     rational class counts once modulo the centre on each side, and the count of 7.7 applies.
  7. Separation. On the side of `H`, the cuspidal classes whose characters of the spherical
     Hecke algebras of `G` are those of `T` are the conjugates of `T`, by the pole at `s = 1` of
     the partial L-function of a pair (as in Lemma 8.11 with 8.13, pp. 177–179). All
     conjugates contribute the same amount, because the test functions on `H` have
     Galois-invariant orbital integrals at the non-split places and are constant terms at
     the others; the common amount is the product of the local traces of items 1 to 5 and is
     not zero. So the side of `G` is not zero, and separation by the Hecke algebras gives a
     cuspidal `Π ≅ Π ⊗ κ` whose Euler factors at the unramified places are those of the
     induction of `T`.

**What the sources give, and what they do not.** At the exceptional places of item 5 of K6
the two local inputs are in Henniart–Lemaire 2010: the `κ`-lift of a generic unitary
component, whose segments are Galois-regular by Tadić's classification (2.9, printed p. 53),
and the nonvanishing of the trace of matched test functions with regular support (4.10,
printed p. 77). The sources read give the regular-support identity, and the comparison of 7.7
for their own special places, inert and unramified, with the matching cusp forms of
Theorem 7.9 (proved in the Appendix, pp. 185–189) at one of them and a global cusp selected by
the test functions (§8). Three arguments of the route are not written there: the twisted
coefficient formula of item 4 of K5 by the argument of Deligne, Kazhdan and Vignéras (the
sources read give the twisted formula only through the orbital expansion of Arthur, which
rests on the invariant local trace formula); the matching of items 3 to 5 of K5 for the
coefficients of item 1; and the comparison for the supplied cusp at special places that may
be ramified.

The last one is arranged as follows. The proof of 7.7 (pp. 167–168) uses, of its two special
places, only that the functions match there; that at one of them both functions are finite
linear combinations of coefficients of supercuspidal representations (7.2 (iv), 7.3 (iv)),
which makes both trace formulas simple; and that at the other the function on `H` is supported
on elliptic elements regular in `G` (7.2 (v), 7.3 (v)), so that only rational classes regular in
`G` occur, each meeting `H(F)` in the `ℓ` classes of the conjugates, with the global transfer
factor trivial on them (Lemma 7.4). That the two places are inert and unramified enters only
through Theorem 7.9, which constructs the cusp forms, and through the selection of a cusp in
§8. In the extended comparison the first special place is `v₀`, with the pair `(φ, f)` of K5 in
place of Theorem 7.9: it needs at `v₀` only that the conjugates of the component of `T` be
pairwise non-isomorphic, and `tr T_{w₀}(f) = c̄ ≠ 0`. The second is `v₀'`, with the pair of
item 2 of K6: `φ` is chosen first, on the side of `G`, near an element `δ` at which the sum of
the conjugates of the character of `T_{w₀'}` does not vanish, and its partner `f`, supported on
strongly regular elliptic elements, comes from the technique of Theorem 3.8 (i) (7.7,
pp. 168–169), which holds for every cyclic extension; `tr T_{w₀'}(f)` is a nonzero multiple of
that sum. Nothing is selected: the given `T` has nonzero traces at `v₀` and `v₀'` and, by items 3
to 5, at the other places, so the conjugates of `T` contribute a nonzero amount (item 7).
The compatibility of global automorphic induction with the local one is stated by Henniart
(2012, cited above) from Arthur–Clozel's base change; only its statement is used as a
reference.

## R3. Compatibility with local components

### Complex places

**Target.** The Library states `RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement`
(`Langlands/Automorphic/Unramified/RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement.lean`):
for a cuspidal `S` over `F` with unitary central character, supercuspidal at the pair, and
*every* unitary isobaric datum `D` over `E` that is a weak base change of `S`, at each complex
place `v` of `F` and each place `w` of `E` above it, `S` has the parameter `ds` at `v` exactly
when `D` has the transported parameter at `w` (Arthur–Clozel, Theorem III.5.1, printed
pp. 212–213, restricted). The Library proves that it implies restricted B7,
`RestrictedCyclicWeakBaseChangeComplexPlaceStatement`
(`restrictedCyclicWeakBaseChangeComplexPlaceReduction`,
`Langlands/Automorphic/Unramified/RestrictedCyclicWeakBaseChangeComplexPlaceReductionProof.lean`),
by applying it to two data: the singleton of a cuspidal weak base change `T` of `S`
(clause (1)), and the Galois orbit of a class `T` of which `S` is a weak induction
(clause (2); the orbit is a weak base change of `S` by `weakInductionOrbitBaseChange`).

**What the comparisons of R1 and R2 would give.** With the test function at one complex
place left free, the comparison of R1 identifies the components at the places above `v` of a
cuspidal weak base change `T` of `S` that is supercuspidal above the pair: this is clause (1)
of restricted B7. The comparison of R2 does the same for a class `T` of which `S` is a weak
induction, with all of K1 to K6; but K6 uses that the conjugates of the component `T_{w₀}` are
pairwise non-isomorphic, which clause (2) does not assume. Clause (2) assumes that `T` is not
isomorphic to a nontrivial Galois conjugate and that `S` and `T` are supercuspidal at the
places of the pair. The local hypothesis follows from these by the comparison of gamma orders
of the special places (below), applied to the pair `(S, S)` with the Galois orbit of `T` above
it: the left side `Σ_a ord_{s=0} γ_{v₀}(S × S^∨ ⊗ κ^a)` counts the `a` with
`S_{v₀} ≅ S_{v₀} ⊗ κ^a` and is at most `ℓ`, while the right side counts the pairs of
isomorphic components at `w₀` in the orbit and would be `ℓ²` if `T_{w₀}` were isomorphic to its
conjugates. Neither comparison reaches the statement for every `D`: `D` may be one cuspidal
class `T` that is *not* supercuspidal above the pair. This happens when the components of `S`
at `v₀` and `v₀'` are isomorphic to their twists by `κ` while `S` is not isomorphic to
`S ⊗ κ`: the components of `T` above the pair are then induced from proper parabolic
subgroups. No cusp form on `GL_n` over `E` at a place of the pair sees `T`, and the functions
that match a coefficient of a component of `S` are not cusp forms. A comparison through such
functions needs the invariant trace formula.

**The route: gamma factors of twists by Hecke characters.** The complex places are therefore
treated without a trace formula, for every `D` at once. The supercuspidal components at the
pair are not used.

1. *Functional equations.* The Library proves the completed functional equation of the
   Rankin–Selberg L-function of a pair of cuspidal realizations of arbitrary ranks over a
   totally complex number field, with the archimedean factors `complexPairLFactor` and
   `complexPairEpsilon` of their complex-place parameters
   (`cuspidalPairGlobalFunctionalEquationTC`,
   `Langlands/Global/Factors/CuspidalPairGlobalFunctionalEquationTCProof.lean`); a Hecke
   character is a cuspidal realization of rank one with its presentation and its parameter
   (`RankOneHecke.cuspidal`, `RankOneHecke.cuspidal_hasComplexPlaceParameter`,
   `Langlands/Automorphic/RankOneHeckeRealization.lean`). `F` is CM, so `F` and `E` are totally
   complex. Every cuspidal realization has a parameter at each complex place
   (`cuspidalArchimedeanParameterExistenceTC`), unique up to permutation
   (`CuspidalOperatorRealization.complexPlaceParameters_perm`,
   `Langlands/Automorphic/CuspidalComplexPlaceParameterUniqueness.lean`).
2. *Comparison of gamma factors.* Let `T_1, …, T_k` be the constituents of `D` and `χ` a Hecke
   character of `F`. Outside a finite set `Σ` of finite places the weak base change relation
   gives the equality of Euler factors
   `∏_a L_v(s, S × χκ^a) = ∏_{w | v} ∏_i L_w(s, T_i × χ ∘ N_{E/F})`, and the same for the
   contragredients: at a place `v` that splits, `κ_v` is trivial and the `ℓ` places above `v`
   contribute the same factor; at an inert place, `∏_a (1 − α ζ^a X) = 1 − α^ℓ X^ℓ`. The partial
   L-functions on the two sides are equal, so by the functional equations the products of
   the gamma factors over the places of `Σ` and the infinite places are equal on the two
   sides.
3. *Removing the finite places.* When `χ` is sufficiently ramified at every place of `Σ`, the
   local L-factors there are `1` on both sides (Jacquet–Piatetski-Shapiro–Shalika, *Rankin–
   Selberg convolutions*, Amer. J. Math. 105 (1983), Proposition 2.13, p. 404), and the gamma
   factors are monomials without zeros or poles; `χ ∘ N` is sufficiently ramified above `Σ`
   when `χ` is. The Library has this step for the twists of a cuspidal pair
   (`CuspidalPairRamifiedGammaOrderStatement`,
   `Langlands/Automorphic/Unramified/CuspidalPairRamifiedGammaOrder.lean`) and uses it in
   `normTwistedPairGammaOrder`. There remains: the function
   `∏_{v' | ∞} γ_{v'}(s, S_{v'} × χ_{v'})^ℓ / ∏_{w' | v'} ∏_i γ_{w'}(s, T_{i,w'} × χ_{v'})` has no
   zero and no pole (`κ` is trivial at the complex places, which split completely).
4. *Isolating one complex place.* The Library proves `cmUnramifiedInfinityRealization`
   (`Langlands/Global/Arithmetic/CMUnramifiedInfinityProof.lean`): for every anticyclotomic
   infinity type `a` of the CM field `F` there are an integer `m > 0` and a Hecke character of
   `F`, unramified at every finite place, with infinity type `m · a`; at the complex place
   `v'`, with the embedding `σ_{v'}` that defines it, its component is
   `z ↦ (z/|z|)^{2 m a(σ_{v'})}`. Taking `a(σ_v) = p` and `a(σ_{v'}) = 2p` for the other complex
   places `v'` gives a character whose weight `k = 2mp ≥ 2p` at `v` is as large as wanted and
   whose weight at every other complex place is `2k`. Its product with a character of finite
   order that is trivial at infinity and sufficiently ramified at every place of `Σ`, of the
   kind chosen in `normTwistedPairGammaOrder` (`ramifiedTwistIsolation`), has the same
   components at infinity and satisfies item 3. The finite-order character may be ramified at
   places outside `Σ`; there the components of `S` and of the `T_i` are unramified, an
   unramified representation twisted by a ramified character has the local L-factor `1` (the
   spherical local factors are products of the factors of the twisted unramified
   characters), on both sides, and the gamma factors there have no zeros or poles. The zeros
   and poles of the archimedean gamma factors of a twist of weight `k` lie at distance about
   `k/2` and more from the origin (item 6 gives the divisor); those of the factors at the other
   complex places, of weight `2k`, lie at distance about `k` and more. So for `k` large a window
   of fixed width around `k/2` or around `−k/2` meets only the divisors of the factors at `v`.
   This gives, for all large weights `k` of this form, the equality of divisors in these windows
   `ℓ · div γ_v(s, S_v × μ_k) = Σ_{w | v} Σ_i div γ_w(s, T_{i,w} × μ_k)`, `μ_k(z) = (z/|z|)^k`,
   which is what item 6 uses.
5. *Galois stability.* The conjugate of `D` by an element of the Galois group is again an
   isobaric weak base change of `S` (`isobaricWeakBaseChangeEquivariance`,
   `Langlands/Automorphic/Unramified/IsobaricWeakBaseChangeEquivarianceProof.lean`), and two
   isobaric data that are weak base changes of the same data are equal:
   `IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery`
   (`Langlands/Automorphic/Unramified/IsobaricWeakBaseChangeUniquenessProof.lean`) derives
   this from the recovery of Euler constituents `CuspidalEulerConstituentRecoveryStatement`,
   which is the third part of the proved theorem `cuspidalSpectralRigidity`. So `D` is stable
   under the Galois group, the parameters of `D` at the `ℓ` places above `v`, read through
   `F_v`, are equal up to permutation, and the identity of item 4 becomes
   `div γ(s, S_v × μ_k) = div γ(s, D_w × μ_k)` in the windows of item 4, for each `w`.
6. *From the divisors to the parameter.* Write a character of `ℂ^×` as `z ↦ z^x z̄^y` with
   `x − y` an integer (`x = t + l/2`, `y = t − l/2` for weight `l` and exponent `t`, as in
   `IsComplexLinked`); its L-factor is `2 (2π)^{−(s + m)} Γ(s + m)` with `m = x` when `x − y ≥ 0`
   and `m = y` otherwise. The parameter of the contragredient of a cuspidal class at a
   complex place is the list of the inverse characters, up to permutation: the Library
   proves the reduction `complexPlaceContragredientParameterReduction`
   (`Langlands/Global/RankinSelberg/ComplexPlaceContragredientReduction.lean`) and its two
   premises, `complexPlaceParameterIrreducible` and `complexStandardPairingParameter`. So the
   gamma factor of a twist of a list of characters `(x_i, y_i)` by `μ_k` is, up to an
   exponential factor, the product of the quotients of the L-factors of the inverse
   characters at `1 − s` by those of the characters at `s`, and by the reflection formula
   its divisor is that of `∏_i Γ(1 − s − y_i + k/2) / Γ(s + x_i + k/2)`. For `k` large this
   function has its poles at the points `1 − y_i + k/2 + n` and its zeros at the points
   `−x_i − k/2 − n`, `n ≥ 0`, and no pole cancels a zero. Hence the identity of item 5 in the
   windows around `k/2` and `−k/2`, for one large `k`, says that the multisets `{x_i}` and
   `{y_i}` of `S` at `v` and of `D` at `w` are equal. Gamma factors of twists give nothing more: they do not see which `x_i` goes with
   which `y_i`.

   The pairing is recovered from the absence of linked characters. Two characters are
   linked when `x − x'` and `y − y'` are nonzero integers of the same sign (the condition of
   Tadić for the reducibility of the principal series of two characters, `IsComplexLinked`
   in `Langlands/Representation/Archimedean/ComplexLargeStandardIrreducibleSplit.lean`). The
   Library proves that the pair L-factor of the parameters of two cuspidal classes with
   unitary central characters at a complex place has no pole in `Re s ≥ 1`
   (`cuspidalArchimedeanPairRegularity`,
   `Langlands/Automorphic/CuspidalArchimedeanPairRegularityProof.lean`). Apply it to a
   constituent and the contragredient of a constituent, the same one or another, in both
   orders: for characters `χ`, `χ'` of their parameters, neither `L(s, χ χ'^{-1})` nor
   `L(s, χ' χ^{-1})` has a pole in `Re s ≥ 1`. If `χ` and `χ'` were linked, `χ χ'^{-1}` would be
   `z^p z̄^q` with `p`, `q` nonzero integers of the same sign, and the L-factor of the one of
   `χ χ'^{-1}`, `χ' χ^{-1}` with negative exponents has a pole at the integer
   `−max(p, q) ≥ 1` or `−max(−p, −q) ≥ 1`. So no two characters of the parameter of a
   unitary isobaric datum at a complex place are linked, whether they come from one
   constituent or from two. Then in each class modulo the integers `x_i < x_j` implies
   `y_i ≥ y_j`: the pairing is order-reversing, and the multiset of the pairs `(x_i, y_i)` is
   determined by the two multisets. This holds for `S` at `v` and for `D` at `w`, so their
   parameters are equal up to permutation, which is the statement.

What the Library has for the route: item 1, the characters of item 4
(`cmUnramifiedInfinityRealization`, `ramifiedTwistIsolation`), the equivariance and the
uniqueness of item 5, and the two archimedean inputs of item 6 (the parameter of the
contragredient and the regularity of the pair L-factor) are proved theorems, and item 3 is
available for the pairs of `normTwistedPairGammaOrder`. It does not have: the equality of
Euler factors of item 2 for pairs with a Hecke character, the isolation of a complex place
from the functional equations (items 3 and 4 assembled for a family of pairs), and the two
combinatorial steps of item 6 (no linked pair in the parameter of a unitary isobaric datum;
two lists without linked pairs and with the same multisets `{x_i}`, `{y_i}` are permutations
of each other).

**Sources.** No source read gives this argument at the archimedean places. Its model is the
comparison of gamma factors by two twists of Henniart–Herb, Lemma 8.13 and 8.14–8.16
(pp. 179–183), for a finite place; the Library's `normTwistedPairGammaOrder`
(`Langlands/Automorphic/Unramified/NormTwistedPairGammaOrder.lean`) is that comparison.
Arthur and Clozel prove Theorem III.5.1 from the comparison of the trace formulas.

### Special places

`TowerBaseChangeHeckeComponentStatement`
(`Langlands/Automorphic/Unramified/TowerBaseChangeHeckeComponentStatement.lean`) is stated for
supplied chains of unitary isobaric data along a tower of cyclic steps of prime degree: two
cuspidal classes `S`, `S'` of the same rank over the bottom field, each the start of a chain of
successive weak base changes that ends at a family of unitary Hecke characters of the top
field, have non-isomorphic components at a finite place `v` with a single place `w` of the top
field above it, when the two families do not have the same local components at `w` up to
order and with multiplicities (`HeckeFamily.SameFiniteComponentsAt`,
`Langlands/Automorphic/Unramified/HeckeFamilyEndpoint.lean`). The two families may share
characters and may have repetitions.

**The route: orders at `s = 0` of gamma factors of pairs.** No trace identity is used, and
the regular test functions at `v₀` are not varied (in K6 the cusp forms at `v₀` are fixed, so a
comparison with varying tests at `v₀` is not available; Henniart–Lemaire 2010, §4.6–4.7,
pp. 73–76, vary the tests away from the fixed special place and treat that place by
L-functions of pairs). At a level of the tower, let `v_j` be the place below `w` (the only one
above `v`). For an isobaric datum `A` at that level whose constituents have supercuspidal
components at `v_j`, let `m_A` be the multiplicity function of these components (a finitely
supported function on isomorphism classes), and put `⟨m, m'⟩ = Σ_ρ m(ρ) m'(ρ)`.

1. *Pairs.* For a pair of unitary supercuspidal representations the order at `s = 0` of the
   gamma factor of the pair is one when the two are isomorphic and zero otherwise
   (`unitarySupercuspidalPairGammaOrder`,
   `Langlands/Representation/RankinSelberg/UnitarySupercuspidalPairGammaOrder.lean`). So
   `Σ_{c ∈ A, d ∈ B} ord_{s=0} γ_{v_j}(c × d^∨) = ⟨m_A, m_B⟩`, the sum over the constituents.
2. *One cyclic step.* Let `A'`, `B'` be weak base changes of `A`, `B` to the next level, and
   `κ_j` the character of the step. The comparison of the functional equations of the pairs
   `(c, d ⊗ κ_j^a)` below and `(c', d')` above under two twists (Henniart–Herb, Lemma 8.13 and
   8.14–8.16, pp. 179–183), with the equality of Euler factors that the weak base changes give
   outside a finite set, gives
   `Σ_{c ∈ A, d ∈ B} Σ_a ord_{s=0} γ_{v_j}(c × d^∨ ⊗ κ_j^a) = ⟨m_{A'}, m_{B'}⟩`.
   The left side is `Q(m_A, m_B) = Σ_{ρ, ρ'} m_A(ρ) m_B(ρ') · #{a : ρ ≅ ρ' ⊗ κ_j^a}`, determined by
   the two multiplicity functions.
3. *Detecting the multisets.* The mixed count alone does not detect unequal multisets: it is an
   inner product of multiplicity functions, and for instance families `{χ, ψ}` and `{χ, η}`
   with three distinct local components have mixed count one. The self-pairings supply the
   norm of the difference. If `m_A = m_B`, then `Q(m_A, m_A) = Q(m_A, m_B) = Q(m_B, m_B)`, so
   `⟨m_{A'} − m_{B'}, m_{A'} − m_{B'}⟩ = ⟨m_{A'}, m_{A'}⟩ − 2 ⟨m_{A'}, m_{B'}⟩ + ⟨m_{B'}, m_{B'}⟩ = 0`
   and `m_{A'} = m_{B'}`.
4. *The tower.* Start from `{S}` and `{S'}`: if `S_v ≅ S'_v`, their multiplicity functions are
   equal, and item 3 applied at each of the `length` steps of the tower gives equal
   multiplicity functions at every level, in particular for the two terminal data at `w`.
   Items 1 to 3 concern the steps only; for the identity tower (`length = 0`, allowed by
   `PrimeCyclicBaseChangeTower`, `Langlands/Automorphic/Unramified/PrimeCyclicBaseChangeTower.lean`)
   there is no step and the terminal datum is `{S}` itself.
5. *The terminal data.* The terminal datum is identified with the family of the rank-one
   realizations of the Hecke characters (`RankOneHecke.cuspidal`,
   `Langlands/Automorphic/RankOneHeckeRealization.lean`) without using a preceding step, so
   uniformly in the length. `EndsAtHeckeFamily`
   (`Langlands/Automorphic/Unramified/HeckeFamilyEndpoint.lean`) says that the terminal
   datum, transported to the top field along `topEquiv`, has the rank of the family and,
   outside a finite set, its Euler polynomials. The Library compares these with the finite
   sum of the rank-one spectral systems of the characters
   (`IsobaricData.HasHeckeFamily.exists_sameEulerPolynomials_rankOne`,
   `Langlands/Automorphic/Unramified/IsobaricHeckeRankOneRecovery.lean`). The
   proved Euler constituent recovery (`CuspidalEulerConstituentRecoveryStatement`, the third
   component of `cuspidalSpectralRigidity`,
   `Langlands/Automorphic/Unramified/CuspidalSpectralRigidityProof.lean`) then identifies the
   constituents of the transported terminal datum, up to order and with multiplicities, with
   the rank-one realizations of the characters. Their components at `w` are the local
   components of the characters, so the multiplicity function of the terminal datum at `w`
   is that of the local characters `(μ_i)_w`. For the identity tower this says that `r = 0`
   and that `S`, transported along the endpoint identifications, is the realization of
   `μ_0`. So `S_v ≅ S'_v` implies that the two families have the same local components at `w`
   with multiplicities, which is the statement read contrapositively.

**What is needed and what is open.** The route needs `S` and `S'` supercuspidal at `v` and,
at every intermediate level, every constituent of each datum supercuspidal at the place below
`w`; the top families need nothing, a character of `GL_1` being supercuspidal. For generic
unitary components that are not supercuspidal the order at `s = 0` of the gamma factor of a
pair is not the indicator of an isomorphism, so item 1 fails for them: B6 for arbitrary
supplied chains is open on this route, and the route reaches the restricted form, for chains
all of whose constituents at every level are supercuspidal at the places above `v` and for
supercuspidal compared components. The
functional equations are not a restriction: `normTwistedPairGammaOrder` takes independent
ranks `r`, `t`, `m`, `n` with supplied engine inputs and compares one pair below with a family
of pairs of fixed ranks above; the engine inputs of an arbitrary pair of independent ranks
follow from the completed equation (`AutomorphicTwistSetup.hasEngineInputs_of_globalEquation`,
`Langlands/Global/Factors/CuspidalPairTwistEngineInputs.lean`), and over totally complex
fields from the proved `cuspidalPairGlobalFunctionalEquationTC` (statement in
`Langlands/Global/Factors/CuspidalPairFunctionalEquationTCStatement.lean`) by
`AutomorphicTwistSetup.exists_engineInputs_tc`
(`Langlands/Automorphic/AssociatedGammaTCReductionProof.lean`). What
remains for item 2 is the assembly of the comparison for families on both sides whose
constituents have varying ranks: products of the pair equations over all constituents and all
powers of `κ_j`. The single-step trace identity `CyclicBaseChangeEllipticTraceIdentityStatement`
is not used; the supercuspidal case of the component statement is
`RestrictedCyclicWeakBaseChangeSupercuspidalStatement`.

**The call in Proposition 4.8.** The Library applies B6 in
`Proposition48Problem.hasDistinctMackeyComponents_of_tower`
(`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerDistinctnessReduction.lean`)
to prove `Proposition48Problem.HasDistinctMackeyComponents`
(`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerParameterData.lean`). There
`T` and `U` are any cuspidal classes over an intermediate field `D` of `L/E`, with unitary
central characters, that are weak automorphic inductions of the Mackey characters of two
different double cosets; they carry no supercuspidality hypothesis. Their chains come from
`Proposition48Problem.exists_mackeyChain` (same file), which composes the unitary weak base
changes supplied at each step of a tower from `D` to `L` (the hypothesis `hBC`) and ends at the
conjugates of the Mackey character; their constituents carry no supercuspidality hypothesis
either. The route does not reach this call as written: for it, the comparison of item 2 is
still required for constituents with generic unitary components that are not supercuspidal.

The call is an instance of the restricted form under the induction hypothesis of Harris's
proof. Harris proves Proposition 4.8 by induction (proof of Proposition 4.8, printed
pp. 201–203, with Definition 4.5, p. 201): at every level of the tower and for every Mackey
constituent of the induced Galois representation restricted to that level, the induction
gives a cuspidal representation weakly associated to it whose component at the place above
`v₁` is supercuspidal (p. 202, the claim proved by induction on `t`; its hypotheses (i)–(iii)
pass to the Mackey characters by transitivity of restriction); at the top level the Mackey
constituents are characters. Suppose accordingly that every Mackey character at every level of
the tower from `D` to `L` has a cuspidal weak automorphic induction with unitary central
character and supercuspidal components at the places above the auxiliary place, for instance
a solution of the corresponding problem of smaller degree (`Proposition48Problem.IsSolution`,
`Langlands/Global/Arithmetic/HarrisProposition48ParityData.lean`, includes a supercuspidal
component at the auxiliary place). Then the chains supplied at the call satisfy the hypotheses
of the restricted form, whatever weak base changes `hBC` chooses:

- (a) `T` and `U` have, outside a finite set, the Euler factors of the weak automorphic inductions
   of their Mackey characters, so they are isomorphic to them by the Euler constituent
   recovery of item 5, applied to two cuspidal classes; their components at the place above
   the auxiliary place are supercuspidal.
- (b) At each level, the datum of the chain has, outside a finite set, the Euler polynomials of the
   restriction to that level of the representation of the Weil group induced from the Mackey
   character: at an unramified place the Satake parameters of a weak automorphic induction
   are those of the induced representation, and a weak base change restricts them to the
   decomposition group above. By Mackey's formula this restriction is the sum, over the double
   cosets of that level, of the representations induced from the Mackey characters of that
   level, whose weak automorphic inductions are supplied by the hypothesis. By the Euler
   constituent recovery, the constituents of the datum are, up to order and with
   multiplicities, these weak automorphic inductions, hence supercuspidal at the place above
   `v`.
- (c) At the top level item 5 identifies the constituents with the realizations of the
   conjugate characters.

The Library does not have this bridge: it has neither a form of
`HasDistinctMackeyComponents` restricted to Mackey constituents with supercuspidal components
nor the derivation of (a) to (c). The bridge belongs to the application in
Proposition 4.8; the comparison of gamma orders is the restricted form above.

## Order of the work

1. R1: the statement of the descent for non-split special places, its reduction to
   `TwistedSupercuspidalCuspFormMatchingStatement`, then the transport of universes, the
   fibre from the proved theorems of step 5, parts 1 and 2, and the distinctness by the
   self-pair pole argument of part 3.
2. R3 at the complex places is independent of R1 and R2: the equality of Euler factors for
   pairs with a Hecke character, the isolation of a complex place from the functional
   equations, the Galois stability of the parameters of `D`, and the archimedean lemmas (no
   linked pair, recovery of the pairing).
3. R3 at the special places is independent of R1 and R2 as well: the comparison of gamma
   orders with families of varying ranks on both sides, then the induction along the tower
   with the norm of the difference of the multiplicity functions, in the restricted form with
   supercuspidal constituents. Its use in Proposition 4.8 needs the bridge (a)–(c) of the
   special places, on the side of the application.
4. R2: K1 (the weighted simple trace formula) and K2 (transfer factors, regular transfer with
   its condition, the statement of the fundamental lemma) are independent of each other; then
   K3; then K4 for discrete series; then K5 and K6.

## Sources

- J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Ann. of Math. Studies 120 (1989): Lemmas I.2.4, I.2.5 (pp. 13–14), Lemma I.2.12
  (p. 19), Theorem I.6.2 and §I.6.2–I.6.3 (pp. 51–57), Lemmas I.6.3, I.6.4 (p. 52),
  Propositions I.6.8, I.6.9 (pp. 59–61), Lemma I.6.10 (pp. 62–64), III (2.1)–(2.3)
  (pp. 199–200), Theorem III.3.1 and its proof (p. 201), Theorem III.4.2 (pp. 202–210),
  Lemma III.4.3 (p. 204),
  Theorem III.5.1 (pp. 212–213),
  Theorem III.6.2 and Lemmas III.6.3, III.6.4 (pp. 215–218).
- G. Henniart, R. Herb, *Automorphic induction for `GL(n)` (over local nonarchimedean
  fields)*, Duke Math. J. 78 (1995), 131–192: 2.2–2.4 (p. 137, linked segments, unitary
  generic representations, Galois regularity), 2.5 (p. 138, L-factors of pairs), 3.2–3.11
  (pp. 139–145), 4.3–4.6 (pp. 148–150), 5.3–5.6 (pp. 151–154), §7 (pp. 162–172), §8 (pp. 173–183), Appendix
  (pp. 185–189).
- G. Henniart, B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. Soc. Math. France 124 (2011): II.4.6 (p. 88), II.4.12,
  Remarque (p. 97), II.6.3–II.6.6 (pp. 119–123); Chapter III, §III.4 (pp. 152–161) has the trace formula comparison for
  induction over function fields, by the same method.
- G. Henniart, *Induction automorphe globale pour les corps de nombres*, Bull. Soc. Math.
  France 140 (2012), 1–17.
- J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un
  lemme fondamental*, Canad. J. Math. 43 (1991), 852–896: the theorem of the Introduction
  (p. 852), II.3–II.4 (the homomorphism `b`, the transfer factor).
- G. Henniart, B. Lemaire, *Intégrales orbitales tordues sur `GL(n, F)` et corps locaux
  proches : applications*, Canad. J. Math. 58 (2006), 1229–1267: the normalization of the
  elliptic orbital integrals and traces (p. 1231; §1.4, p. 1236), §4.2 (pp. 1252–1255), the
  covariance of twisted characters; Corollaire 4.2.4 (p. 1254) and §4.3 (pp. 1255–1256), as a
  comparison only (not used).
- P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  `p`-adiques*, in J. N. Bernstein, P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations
  des groupes réductifs sur un corps local*, Travaux en cours, Hermann, Paris, 1984, 33–117:
  Introduction §g, printed pp. 36–37, Schur's relations and formula (a) for the elliptic
  orbital integrals of coefficients.
- J. Arthur, *On the Fourier transforms of weighted orbital integrals*, J. reine angew. Math.
  452 (1994), 163–217: Theorem 4.1, Theorem 5.1 (pp. 186–187) and §6 (pp. 193–194), cited only
  to locate the invariant local trace formula in the proof of the orbital expansion.
- G. Henniart, B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84: 2.6 (p. 50), `κ`-lifts with traces modulo the centre of
  `G`; §2.9 (p. 53), the existence of `κ`-lifts of generic unitary representations, whose
  segments are Galois-regular by Tadić's classification; §4.3–4.10 (pp. 71–77), the global
  comparison with one special place, with in §4.10 (p. 77) the nonvanishing of the trace of
  matched regular test functions at the other places; §5.1 (pp. 79–80), the fundamental lemma in residue characteristic at most `n`.
- G. Henniart, *Une preuve simple des conjectures de Langlands pour `GL(n)` sur un corps
  p-adique*, Invent. Math. 139 (2000), 439–455: Appendix A.2 (p. 453), the form of generic
  unitary representations (from Zelevinsky, Theorem 9.7, and Tadić, Theorem D).
- H. Carayol, *Représentations cuspidales du groupe linéaire*, Ann. Sci. École Norm. Sup. (4)
  17 (1984), 191–225: Proposition 3.4 (p. 201).
- H. Jacquet, I. I. Piatetski-Shapiro, J. Shalika, *Rankin–Selberg convolutions*, Amer. J.
  Math. 105 (1983), 367–464: Proposition 2.13 (p. 404).
- M. Tadić, *`GL(n, ℂ)^` and `GL(n, ℝ)^`*, in Automorphic Forms and L-functions II. Local
  Aspects, Contemp. Math. 489 (2009), 285–313: §3 (p. 11 of the author's version), linked
  characters, as transcribed in the Markdown of the Library module
  `Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit`.
- D. Kazhdan, *On lifting*, Lie Group Representations II, Lecture Notes in Math. 1041 (1984),
  209–249.
- M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field, `n < p`*,
  Invent. Math. 134 (1998), 177–210: proof of Lemma 1.6, pp. 187–188; proof of
  Proposition 4.8, pp. 200–203.
- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres
  Bordeaux 13 (2001), 167–187: 5.7–5.9, pp. 177–181.
