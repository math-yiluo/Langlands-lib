# Kottwitz's Lefschetz geometric side on the Harris CM tower: the four inputs

> **Convention update.** Read the older unrestricted chart here as a conditional route. For Frobenius at `vθ` on the normalized tower the right-frame test uses `θ.comp (starRingEnd ℂ)`. The [proved route via purity](theorem-12-purity-route.md) uses regular support. The regular comparison also changes the CM index, so imposing regular support alone does not give the required statement. See [CM place and frame conventions](cm-frame-frobenius-conventions.md).

`CMHarrisKottwitzLefschetzGeometricSideStatement`, in
`Langlands/Shimura/PEL/RightFrame/HarrisTaylorCMKottwitzTraceSides.lean`, states
Kottwitz's passage from the Lefschetz number of `h_λ ∘ Φ_v^j` on the λ-adic cohomology
of a level of the Harris CM tower to the geometric side of the trace formula (4.1).
The source is R. E. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), printed pp. 658–663. Besides the
specialization of the cohomology and of the Hecke operators to the special fibre at the
place `v`, the passage takes four inputs from outside that paper:

- **A**, representability of the integral moduli problem;
- **B**, the Lefschetz formula for a Frobenius power composed with a correspondence;
- **C**, the point count (5.1);
- **D**, Lemma 4.1.

This page fixes the statement form, scope, source, inputs and consumer of each block. It
also records what the copies of weil-conjectures and of the Stacks formalization contain
for B and C, and the normalizations that the Lefschetz side and the spectral side of the
trace formula share.

Sources, with the printed pages used here:

- [Inv] Kottwitz, Invent. Math. 108 (1992), 653–665: the vanishing of `𝔎(I₀/ℚ)` in §2
  (Lemma 2) on p. 658, (4.1) and Lemma 4.1 on p. 660,
  (5.1) on pp. 661–662, (5.2) on p. 663.
- [JAMS] Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
  Soc. 5 (1992), 373–444. The Lefschetz step is on pp. 375–376. The moduli problem,
  representability, smoothness and properness are in §5, pp. 389–392. Virtual abelian
  varieties and Honda–Tate theory are in §10, pp. 402–410. Counting fixed points is §16,
  pp. 429–434. The counts (19.5) and (19.6) are on p. 442.
- [K90] Kottwitz, *Shimura varieties and λ-adic representations*, in *Automorphic Forms,
  Shimura Varieties, and L-functions*, Part I (1990), 161–209. The invariant of a triple
  is defined in §2, the global inner form is constructed in §3, pp. 171–172, and its
  sign product is used in §4, p. 174. Retained source
  `kottwitz-1990-shimura-varieties-lambda-adic-representations`, SHA-256
  `f64cd2fe4e3e71b844e9787e12cef417d7df2b3417369fbe2c2ce8a50cc262e7`.
- [K86] Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275
  (1986), 365–399: §6, pp. 381–382 (the assumption `G_der` simply connected on p. 381;
  Lemma 6.3, the definition of `obs(γ)` in 6.5 and Theorem 6.6, with the hypothesis that
  `G_sc` has no factors of type `E₈`, on p. 382), and the calculation ending in (9.6.5)
  on p. 395.
- [K83] Kottwitz, *Sign changes in harmonic analysis on reductive groups*,
  Trans. Amer. Math. Soc. 278 (1983), 289–297. The local sign formulas are
  on pp. 289–290 and 295–297. The product formula is the last proposition on p. 297.
  Retained source `kottwitz-1983-sign-changes`, SHA-256
  `9bdbf64858d46793ef9177c0ff542c78c885d4f5519d8dd742fe7418aea3980c`.
  [Published article](https://doi.org/10.1090/S0002-9947-1983-0697075-6)
- [SGA 4½] *Rapport sur la formule des traces*, Théorème 3.2, Remarque 3.6 and
  paragraph 3.8, printed pp. 86–88.
- [Var] Y. Varshavsky, *Lefschetz–Verdier trace formula and a generalization of a
  theorem of Fujiwara*, Geom. Funct. Anal. 17 (2007), 271–319 (arXiv math/0505564v2):
  Theorem 2.1.3, Corollary 2.2.4(b), Theorem 2.3.2.

## Normalizations fixed by the target

The target fixes the following, and a spectral-side statement for the same test
functions must use them unchanged.

- **Measure.** `μ_H` is a measure on `KottwitzGlobal.QuotientPoints σ`, where
  `A_G(ℝ)⁰ \ G(𝔸) = G₁ × G(𝔸_f)`. It satisfies `KottwitzGlobal.IsProductHaar σ μ₁ K_U μ_H`:
  it is the product of the given Haar measure `μ₁` on `G₁` and the Haar measure on
  `G(𝔸_f)` that gives `K_U` volume one.
- **Geometric side.** `Γ` is a `KottwitzGlobal.GeometricSide σ μ_H f_∞ φ`, and
  `Γ.value = ∑_γ vol(Γ_γ \ C_γ) O_γ(f_∞ ⊗ φ)`. Here `f_∞` is
  `KottwitzReal.packetAverage D fInf`. The finite test function is
  `φ = KottwitzGlobal.heckeConvolution ι h (KottwitzGlobal.splitLocalTest σ p₀ K^{p₀} f_j)`
  with `f_j = B.fj`, and `h = levelHeckeCombination (inverseOpposite U.obj) K_λ s c`.
- **Galois side.** The Lefschetz side is
  `ι(∑_{i ≤ 2(n−1)} (−1)^i tr(h_λ ∘ Φ_v^j | N^i_λ))`, computed by
  `cmHarrisTowerFixedHeckeGaloisTrace`. `Φ_v` is the image under `localRestriction v` of the
  geometric Frobenius `geometricFrobeniusLift v` at the place `v` of `F` determined by `θ`.
- **Hasse kernel.** The factor `|ker¹(ℚ, G)|` multiplies `Γ.value` on the Lefschetz
  side. It is the number of copies of the canonical model in the moduli scheme
  ([JAMS] §8, p. 400, and (19.5)–(19.6), p. 442).

For the Harris data with `D.IsDivision`, which the target assumes, Lemma 4.1 (block D)
identifies `Γ.value` with `τ(G) ∑_{γ₀} SO_{γ₀}(f_∞ ⊗ φ)`. Here `γ₀`
runs over the stable classes of `G(ℚ)`, and the Tamagawa measures are related to
`μ_H` by the same unit-volume convention at `K_U`.

## Block A: representability of the integral moduli problem

**Statement form.** Let a Harris prime-local datum (`HarrisKottwitzPrimeLocalDatum`) be given at a prime `p` unramified
in `F`, with a hyperspecial level `K_p` (`PrimeLocalHyperspecialLevel`). For every
sufficiently small tame level `K^p`, the integral presheaf
`WithAwayLevel.classTowerPresheaf` (in `HarrisKottwitzPrimeToLevelPresheaf`) at `K^p` is
represented by a scheme smooth over the localization of the ring of integers of the
reflex field at `p`. The tame transition and translation maps are finite étale, and the
universal abelian scheme is part of the represented data. If moreover the underlying
algebra `A` of the Harris data `D` is a division algebra (`D.IsDivision`, in
`Langlands/Shimura/Unitary/DivisionCondition.lean`: every nonzero element of `A` is a
unit), then the representing scheme is proper. In Kottwitz's notation `B = V = A` and
`End_B(V) = A^op`, so this is his hypothesis that `End_B(V)` is a division algebra. The
target supplies it through its hypothesis `_hdiv`, and the Library states the rational
case the same way (`DivisionCMRepresentabilityStatement`, in
`HarrisTaylorCMDivisionRepresentabilityStatement`). Without it the statement would be
false: for `A` a full matrix algebra the generic fibre can be a non-compact unitary
Shimura variety. The block also proves the published `GenericFibreComparisonStatement`
(in `HarrisKottwitzGenericFibre`). That statement identifies the generic restriction of
the integral presheaf with the rational Harris presheaf at the product levels, and the
block does not restate it.

**Scope.** The block uses the Harris tuples, not general PEL data. The only integral PEL
moduli presheaf in the Library is the one for Harris prime-local tuples
(`WithAwayLevel.classTowerPresheaf`). Mumford's functor of polarized abelian schemes with
full level-`n` structure over bases on which `n` is invertible
(`PolarizedFiniteLevel.moduliFunctor`) is integral too, but has no endomorphism
structure. A general PEL form would first need a second integral presheaf
construction of the same size, so it does not come at little cost.

**Source.** [JAMS] §5, pp. 389–392:

- representability for small `K^p` by relative representability over Mumford's moduli
  space, p. 391;
- smoothness by Grothendieck–Messing deformation theory, p. 391;
- properness when `End_B(V)` is a division algebra, by Néron models, semistable
  reduction and the valuative criterion, p. 392.

**Inputs.** From the Library:

- the Harris moduli data and the rational representability hypothesis
  `CMRepresentabilityStatement`;
- abelian schemes, polarizations and level structures under `Langlands/AbelianScheme/`,
  including the polarized finite-level moduli results in
  `Langlands/AbelianScheme/PolarizedFiniteLevel/`.

- for the properness argument of [JAMS] p. 392, Néron models and semistable reduction
  of abelian varieties under `Langlands/AbelianScheme/`: the interface `NeronModel`, the
  existence theorem `Langlands.AbelianScheme.neronModelExistence`
  (`NeronModelExistenceStatement`: every abelian variety over the fraction field of a
  discrete valuation ring has a Néron model), the torus-rank bounds of the special fibre
  in `NeronTorusRank`, and Grothendieck's semistable reduction theorem
  `PotentialSemistableReductionStatement` with its reduction
  `potentialSemistableReductionFromRaynaud` to Néron existence and Raynaud's criterion.

A search of the Library and of both copies for Grothendieck–Messing deformation theory
found it only in Markdown pages, not in Lean. It is the main missing input of the block,
needed for smoothness.

**Consumer.** The reduction of the target uses A for two things: the geometric points
of the special fibre at `v` are moduli data over `F̄_p`, and the coefficient sheaves
extend from the ℓ-power torsion of the integral universal abelian scheme. Smooth proper
models of the finitely many levels involved exist for almost all `p` without A
(`exists_cmHarrisCoefficientModel` in `HarrisKottwitzCoefficientModel`). The moduli
interpretation of their special fibres needs A.

## Block B: the Lefschetz formula for a Frobenius power composed with a correspondence

**Statement form.** Let `X₀` be smooth and proper over a finite field `𝔽_q`, with
`X = X₀ ⊗ 𝔽̄_q` and `F` the `q`-Frobenius. Let `c₀ = (c₁, c₂) : C₀ ⟶ X₀ × X₀` be a
correspondence over `𝔽_q` with `c₁` finite étale and `c₂` proper, and `c` its base change
to `𝔽̄_q`. Let `L = (L_k)_k` be a compatible system of finite locally constant sheaves of
`𝒪_λ/λ^k`-modules with flat stalks on `X₀`, and `u : c₂^* L ⟶ c₁^* L` a map of systems on
`C₀`. Since `X₀`, `c₀` and `L` are defined over `𝔽_q`, `F^j` acts on the cohomology of `X`
and on the stalks through the Frobenius structure of `L`. The fixed points are
`Fix(F^j ∘ c) = {y ∈ C(𝔽̄_q) : c₁(y) = F^j(c₂(y))}`. For every `j ≥ 1`,

`∑_i (−1)^i tr(u ∘ F^j | K_λ ⊗ lim_k H^i(X, L_k)) = ∑_{y ∈ Fix(F^j ∘ c)} tr(u_y ∘ F^j_y | K_λ ⊗ lim_k (L_k)_{c₁(y)})`.

The sum on the right is finite, and each local term is the naive stalk trace without
multiplicity. Cohomology is `EtaleDerivedSections.cohomology` of sheaves of modules on the
small étale site, the form in which the Library states the cohomology of the Harris tower.

**Scope.** The statement is general and goes in the general étale cohomology directory
`Langlands/Geometry/`, not under the Harris modules. When `c₁` is étale, every fixed
point of `F^j ∘ c` is transversal for every `j ≥ 1`, because `dF = 0`; this is the remark
of [SGA 4½] Rapport 3.6, p. 88, for the graph of `F`. In Varshavsky's terms the
correspondence is contracting at every fixed point, so no condition "`j` large" enters.

**Source.** [JAMS] pp. 375–376 ("by the Lefschetz formula"). [SGA 4½] Rapport,
Théorème 3.2, Remarque 3.6 and paragraph 3.8, pp. 86–88: the Frobenius case, and the
reduction of the general proper case to the Lefschetz–Verdier formula. The local terms of
contracting correspondences are Theorem 2.1.3 of [Var]; Corollary 2.2.4(b) there gives
contraction of the Frobenius twist near every closed point once `q^n` exceeds the
ramification of the quasi-finite leg, hence for every `n ≥ 1` when that leg is étale. The
generalization of Fujiwara's theorem is [Var] Theorem 2.3.2. The weil-conjectures copy
cites [Var].

**Inputs.** From weil-conjectures (pinned commit `a25955cd`), see below:

- the Lefschetz–Verdier formula;
- Varshavsky's theorem on contracting correspondences;
- the Frobenius local terms.

These are stated in its pro-étale setting with `ℚ̄_ℓ`-coefficients. No Library module
uses both `EtaleDerivedSections` and the pro-étale coefficients `ProEtale.CondensedRing`
(checked by search), so using these results needs a comparison of the two cohomologies,
compatible with pullback, finite étale trace and Frobenius. Such a comparison is part of
the cost of B.

**Consumer.** The reduction of the target applies B on the special fibre of the model at
`v`, with `c` the Hecke correspondence of `h` and `u` its coefficient map.

## Block C: the point count (5.1), with Honda–Tate and Dieudonné theory

**Statement form (count).** Take the integral models of block A at an unramified `p₀`
with hyperspecial level, `j ≥ 1`, and the Hecke element `h^{p₀}` away from `p₀`. The
right side of B for the Hecke correspondence of `h^{p₀}` and the coefficient system of
`W` is

`|ker¹(ℚ, G)| · τ(G) ∑_{γ₀} ∑_{(γ, δ)} e(γ, δ) O_γ(h^{p₀}) TO_δ(φ_j) tr ξ(γ₀) vol(A_G(ℝ)⁰ \ I(∞)(ℝ))⁻¹`,

which is [Inv] (5.1), pp. 661–662, after [JAMS] (19.5), p. 442. The triples range over
the classes of the Library's `KottwitzTriple` and `KottwitzTriple.EllipticClasses` (in
`HarrisKottwitzTriples`), with `twistedOrbitalIntegral` for `TO_δ`. The test function
`φ_j` comes from the local test datum `KottwitzLocal.TestDatum`. Condition (c) of [Inv]
p. 662 is dropped because `TO_δ(φ_j)` vanishes off it, as `HarrisKottwitzTriples.md`
records.

**Statement form (general inputs).** These go in general directories, only as far as
§§10, 14, 16–18 of [JAMS] use them for (19.5)–(19.6):

- Tate's theorem on homomorphisms of abelian varieties over finite fields, at `ℓ ≠ p` and
  at `p` through Dieudonné modules;
- Honda–Tate theory: simple abelian varieties over `𝔽_q` up to isogeny correspond to
  Weil `q`-numbers up to conjugacy, with the centre and local invariants of `End⁰`
  ([JAMS] §10 states the form used, pp. 402–410);
- the Dieudonné module of a `p`-divisible group over a perfect field, with its Frobenius
  and duality ([JAMS] p. 407 uses injectivity of the map to Dieudonné modules).

**Scope.** The count is stated for the Harris tuples, because its index set and its
moduli data are those of block A. Honda–Tate and Dieudonné theory are stated for abelian
varieties and `p`-divisible groups over finite and perfect fields.

**Source.** [JAMS] §10 (pp. 402–410), §14, §16 (pp. 429–434), §§17–18, and (19.5)–(19.6)
(p. 442). [Inv] (5.1), pp. 661–662, using the vanishing of `𝔎(I₀/ℚ)` established in [Inv] §2, Lemma 2, p. 658.
Honda's and Tate's original papers are cited by [JAMS] as [H], [T2] and [T3].

**Inputs.** From the Library: `KottwitzTriple`, twisted orbital integrals
(`Langlands/TraceFormula/TwistedOrbital`), the local test datum and spherical base change
(`Langlands/Shimura/Unitary/`), and block A. The weil-conjectures copy has abelian varieties
over a field: `IsAbelianVariety`, multiplication by `n`, torsion and the `ℓ`-adic Tate
module (`WeilConjectures/AlgebraicGeometry/AbelianVariety/`). It defines `q`-Weil numbers
of weight `w`, `IsWeilNumber q w α` in `WeilConjectures/ZetaLinearAlgebra/WeilNumbers.lean`
(algebraic over `ℚ`, with every complex embedding of absolute value `q^{w/2}`), with
invariance under algebra homomorphisms and equivalences. This definition can be reused:
Honda–Tate's Weil `q`-numbers are the algebraic integers `α` with `IsWeilNumber q 1 α`.
Kottwitz's `c`-numbers ([JAMS] p. 376) also ask that the image of `α` under every
embedding into `ℚ̄_p` be integral, besides the absolute value `c^{1/2}` at every complex
embedding. The copy has no Honda–Tate theory and no Dieudonné modules. In the Library,
Dieudonné modules
occur only in Drinfeld's setting of formal modules (`Langlands/Geometry/FormalGroup/`)
and in algebra (the Dieudonné determinant, Cartan–Dieudonné generation); there are none of `p`-divisible
groups or abelian varieties (checked by search).

**Consumer.** The reduction of the target, with block B.

## Block D: Lemma 4.1

**Statement form.** Let `D` be Harris data with `D.IsDivision` and
`σ = D.rationalInvolution`, with group `G`. For test functions `f_∞ ⊗ φ` and
geometric-side data `Γ : KottwitzGlobal.GeometricSide σ μ_H f_∞ φ`, the value `Γ.value`
(the left side of (4.1)) equals `τ(G) ∑_{γ₀} SO_{γ₀}(f_∞ ⊗ φ)`. The sum runs over the
stable conjugacy classes of `G(ℚ)`, with Tamagawa measures compared to `μ_H` as above.

**Scope.** The block is stated for the Harris data with `D.IsDivision`, not over all
involutions. `KottwitzGlobal.GeometricSide` is defined for every involution of every
finite-dimensional `ℚ`-algebra (`HarrisKottwitzGeometricSide`), but `Γ.value` is the left
side of (4.1) only when the volumes `vol(Γ_γ \ C_γ)` are finite; otherwise
`ENNReal.toReal` turns an infinite volume into `0` (the docstring of that module says
so). Lemma 4.1 itself needs, besides the vanishing of `𝔎(I₀/ℚ)` for every semisimple
`γ₀`:

- `G` connected reductive with simply connected derived group, and `G_sc` without
  factors of type `E₈` ([K86] §6, pp. 381–382, whose `obs(γ)` the lemma copies);
- `G/A_G` anisotropic over `ℚ`, and the embedded positive real scalars equal to
  `A_G(ℝ)⁰` ([Inv] p. 660 and the docstring of `HarrisKottwitzGeometricSide`).

Over any field the Library has `IsConnectedReductive`
(`Langlands/GroupScheme/Reductive/Basic.lean`), `derivedSubgroup` and `IsDerivedSubgroup`
(`Langlands/GroupScheme/Derived/Basic.lean`), `IsSimplyConnected`,
`IsSimplyConnectedCover` and `IsSimplyConnectedDerivedCover`
(`Langlands/GroupScheme/SimplyConnected/`), with the existence of simply connected
central covers proved as `simplyConnectedCoverExistence`, and `IsAnisotropic`
(`Langlands/GroupScheme/Rational/SplitTorus.lean`). For an involution `σ` with a basis
`b`, `AlgebraInvolution.SchemeModel.groupScheme b σ` is the similitude group scheme, with
its points compared to the similitude groups by `AlgebraInvolution.SchemeModel.affinePointsEquiv`;
for the Harris data it is `D.rationalGroupScheme`
(`Langlands/Shimura/Unitary/RationalGroupScheme.lean`).

The block is still stated only for the Harris data with `D.IsDivision`. The reason is
mathematical: besides the conditions above, Lemma 4.1 needs the vanishing of `𝔎(I₀/ℚ)`
for every semisimple `γ₀`, and [Inv] proves this only for Kottwitz's division-algebra
groups (§2, Lemma 2, p. 658). For the Harris data with `D.IsDivision` all the conditions
are those of Kottwitz's setting in [Inv] §1, where `D` is a division algebra:

- `G` is connected reductive: `rationalSimilitudes_connectedReductive`
  (`HarrisTaylorCMAdelicCompactness`);
- `G_der` is the special unitary group of `(A, *)`; over `F₀` it is an inner form of the
  quasi-split special unitary group of `F/F₀` (of type ²A_{n−1}, an outer form of `SL_n`
  when `n ≥ 3`; after base change to `F` it is `SL_1(A)`), hence simply connected of
  type `A` ([Inv] §1, p. 654: `G₀` is the restriction of scalars of an inner form of the
  unitary groups over `F₀` associated to `F/F₀`);
- `G_der` is anisotropic over `ℚ`, since a division algebra has no nonzero nilpotent
  elements ([Inv] uses this at the start of §2, p. 658); in the Library,
  `unitaryGroupScheme_isAnisotropic` (`Langlands/Shimura/Unitary/DivisionSimilitudeSplitCentre.lean`)
  proves that the unitary group of a division algebra with involution has split rank zero;
- `G/A_G` is anisotropic over `ℚ` ([Inv] p. 660), and `A_G(ℝ)⁰` is the group of
  positive real scalars (the docstring of `HarrisKottwitzGeometricSide`); in the Library,
  `scalarTorus_isSplitComponent` (same module) proves that the scalar torus is the split
  component of the division similitude group;
- `𝔎(I₀/ℚ)` vanishes by [Inv] §2, Lemma 2, p. 658.

**Source.** [Inv] Lemma 4.1, p. 660, which copies the definition of `obs(γ)` from [K86]
§6 (6.5, p. 382) and the calculation ending in (9.6.5) on p. 395, with `γ₀` semisimple in
`G(ℚ)` instead of in a quasi-split inner form.

**Inputs.** From the Library: `KottwitzGlobal.GeometricSide` and `IsProductHaar` (in
`HarrisKottwitzGeometricSide`), and the stable class measures of
`HarrisKottwitzStableClassEnumeration` (`HarrisKottwitzStableClassMeasuresStatement`); for
the group-theoretic conditions, `rationalSimilitudes_connectedReductive`
(`HarrisTaylorCMAdelicCompactness`), and `scalarTorus_isSplitComponent` and
`unitaryGroupScheme_isAnisotropic` (`Langlands/Shimura/Unitary/DivisionSimilitudeSplitCentre.lean`,
division case). Neither copy contains Lemma 4.1.

**Consumers.** The reduction of the target, which passes from (5.2) to `Γ.value`, and
Kottwitz's Lemma 4.2 (`HarrisKottwitzPseudoStabilizationStatement`), whose proof in
[Inv] p. 661 applies Lemma 4.1 to two test functions with the same stable orbital
integrals.

## Sign reciprocity for the two centralizers

Let \(L/L_0\) be a quadratic extension of number fields with \(L\) totally
complex and \(B\) a central simple \(L\)-algebra with involution of the
second kind. For the unitary group over \(L_0\), the sign at a finite
place is \((-1)\) to the difference of the split ranks of the quasi-split
and actual groups, as in `KottwitzLocal.centralizerSign`. At a real place,
degree \(d\) and actual signature \((a,b)\) give
\((-1)^{\lfloor d/2\rfloor\lceil d/2\rceil+ab}\). At a complex place of
\(L_0\) the sign is \(1\). The signs are \(1\) at almost all places and
their product is \(1\). To obtain the sign of a group of similitudes with
rational multiplier, use its adjoint factors. For each unitary factor
over \(L_0\), the sign at a rational place is the product over the places
of \(L_0\) above it.

For C, original condition (c) in [Inv, p. 662] supplies the central
character condition used to define \(\alpha(\gamma_0;\gamma,\delta)\)
in [K90, §2], with the correction in [JAMS, §19]. The vanishing of
\(\mathfrak K(I_0/\mathbf Q)\) in [Inv, Lemma 2] then makes \(\alpha\)
trivial. The construction in [K90, §3, pp. 171–172] gives a global inner
form \(I\) whose localizations are the ordinary centralizer of \(\gamma\)
away from \(p\), the twisted centralizer of \(\delta\) at \(p\), and the
inner form compact modulo the split centre at infinity. The latter
gives `KottwitzReal.compactFormSign`. The product of these signs is \(1\)
by reciprocity for this \(I\), as in [K90, §4, p. 174]. The enlarged
elliptic triple sum uses `TripleOrbitalData.sign`, the product of the
three local factors. Off condition (c), the contribution vanishes
because \(\mathrm{TO}_{\delta}(\phi_j)=0\).

For D, the unitary factors arise from the centralizer of a rational
semisimple element. Use the actual real signatures in
`KottwitzReal.centralizerSign`, as in `KottwitzReal.stableOrbitalIntegral`,
and the finite factors in `FiniteOrbitalMeasures.sign`. The fixed fields
of the centre factors can have complex places, whose contributions are
trivial. In both applications the local group identifications and the
passage to adjoint factors give the signs attached to the orbital
integrals.

For CM extensions \(L/L_0\) with \(L_0\) totally real, the Library
has local formulas for the unitary discriminant algebra in degree
\(2m\). At a finite place split in \(L\),
`localInvariant_discriminant_at_split` in `DiscriminantPresentation`
gives \(m\) times the invariant of the chosen upper factor.
At a nonsplit finite place with zero upper completed Brauer invariant,
`localInvariant_discriminant_at_nonsplit` gives the quadratic character
of the signed Hermitian determinant, with values written as \(0\)
or \(1/2\). At real places `realLocalInvariant_discriminant` gives
the signature calculation. Comparing these local invariants with the
split ranks and signatures gives the local signs in the corresponding
cases. The odd-degree local signs have even exponent.

For general number fields, including fixed fields with complex
places, the source for finite support and the sign product is
Kottwitz's proposition for reductive groups over number fields.
It applies Brauer reciprocity to the local sign invariants.
[K83, p. 297](https://doi.org/10.1090/S0002-9947-1983-0697075-6)

## The reduction

The specialization and Lefschetz steps use A and B. The exceptional set includes
the primes excluded by the integral-model theorem and the primes needed to make the
finite Hecke support tame. For every compatible unramified chart `c'` at a remaining
prime, the reduction needs a `HarrisKottwitzPrimeLocalDatum` and a
`PrimeLocalHyperspecialLevel` with `c'.level = Kp.level.subgroup`. This comparison
identifies the local level in the target with the lattice stabilizer of the moduli
problem. The division-algebra hypothesis is used for properness in A.

Apply the normal-refinement Lefschetz formula to each Hecke summand.
`cmIntegralTameHeckeFixedPointSum_refinement` gives the index of the refinement
in the Hecke intersection, which is also the denominator in
`cmHarrisLambdaNormalTrace_comp_transporter`. The local calculation must identify
the uniformizer reductions of the transporter and weighted reverse maps with
the refined coefficient map at the Hecke intersection. Cancelling the refinement
index and the extra scalar of the reverse map leaves the trace normalization
`traitFixedPointSum / M.transportScalar` used in the point count.

Put \(\theta_{\rm Reflex}=\theta\circ\mathrm{conj}\). Write \(v_c\) for the
count place selected by \(\theta_{\rm Reflex}\) and \(v_\theta\) for the place
selected by \(\theta\), both at `C.distinguishedEmbedding`.
`harrisPlace_conjugatedBase` identifies \(v_\theta\) as the conjugate of
\(v_c\). With \(f_c=[\kappa(v_c):\mathbf F_p]\) and
\(d_c=\mathrm{localDegree}(p,\theta_{\rm Reflex},C.\mathrm{hodgeFunction})\),
the count uses \(j_{\rm Reflex}=f_cj/d_c\).
`harrisReflexExtensionDegree` gives \(d_cj_{\rm Reflex}=f_cj\).
The residue fields at \(v_c\) and \(v_\theta\) have the same size, and
`cmConjugatePlaceClosedModelIso` compares the closed model fibres. An equality
of fixed-point sums also requires transport of both correspondence legs and
the coefficient map compatibly with the residue Frobenius on the geometric
fibres.

The proposed regular-support endpoint
`CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement` restricts the
contributing rational classes to torus centralizers by support at an auxiliary
place. For each regular class with elliptic real contribution, the proposed
`HarrisKottwitzRegularPointCountStatement` would use the finite covolume
\(\operatorname{vol}(T(\mathbb Q)\backslash T(\mathbb A_f))\) of [JAMS] (19.2),
p. 441, and the relative Hasse-kernel cardinality of the count in (19.5), p. 442.
The proposed `HarrisKottwitzRegularGeometricSideStatement` would regroup
\(\Gamma.\mathrm{value}\) with the same weights, using the regular real orbital
values to cancel the real covolume. This comparison uses compatible centralizer
measures and quotient measures, with ambient Haar normalized at the compact
levels and the full moduli Hasse-kernel factor outside the common sum.

Local matching for the count datum identifies its twisted orbital sum with
the stable orbital sum of its own spherical image at
\((\theta_{\rm Reflex},j_{\rm Reflex})\). The published target assumes matching
for the datum at \((\theta,j)\). To use that hypothesis, the proposed
`CMHarrisKottwitzRegularCountTestComparisonStatement` would need to identify the
two weighted sums over regular rational stable classes with elliptic real
contribution. The count uses the twisted orbital sums of its test and the
target uses the stable orbital sums of its spherical image. The comparison
must account for the transported triples and the weights from the away test,
trace character, torus covolume and relative Hasse-kernel cardinality.
Equality of the Frobenius extension degrees alone leaves this comparison open.
At a split rank-three prime with \(j=1\), the determinant valuations in the
same distinguished matrix factor are \(1\) for the count support and \(2\) for
the target support. A regular class meeting the count support has zero orbital
integral for the target local test in that class.
[Comparison of the count and target tests](kottwitz-count-target-test-comparison.md)

The proof programme for the regular semisimple part of the local matching input uses
cyclic base change for unitary similitudes, followed by the specialization to
`φ_j` and its Satake image. [Regular stable base change for unramified unitary groups](../harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md)

## What the copies hold

**weil-conjectures** (the pinned package, `WeilConjectures/TraceFormula/`):

- `ProEtale.CondensedRing.weilTraceFormula` (`Statement.lean`): the
  Grothendieck–Lefschetz formula for separated schemes over a finite field, for the
  Frobenius twisted by an automorphism `e` with `e^m = 1`. It has no correspondences.
- `ProEtale.CondensedRing.Correspondence.trace_globalOperator_eq_integral_traceClass` and
  `trace_globalOperator_eq_sum_localTerm` (`LefschetzVerdier.lean`): the Lefschetz–Verdier
  formula for an endocorrespondence of a proper scheme with proper ordinary leg.
- Varshavsky's theorem for contracting correspondences: `ContractingLocalTerm.lean`, and
  `ContractingGraph.lean` for graphs.
- A contraction criterion for graph correspondences (`ContractingGraphCriterion.lean`).
- The local term of the Frobenius graph (`FrobeniusLocalTerm.lean`, `FrobeniusCorrespondence.lean`).

All of these are in its pro-étale condensed setting with `ℚ̄_ℓ`-coefficients. The copy has
no contraction criterion for correspondences with étale first leg composed with
Frobenius. Such a criterion needs a step that restricts the correspondence near a fixed
point, because `IsContractingAt` (`LocalTermLocality.lean`) also asks that the fibre of
the first leg through the fixed point be that point alone. For abelian varieties the copy
has the basic theory over a field and the `q`-Weil numbers listed under block C, and no
Honda–Tate or Dieudonné theory.

**Stacks extract** (`StacksCore/`, `StacksFrontier/`, from the Lean formalization of the
Stacks project by AxiomMath, commit `c496df0d`): a search of its Lean files found no
Lefschetz or trace formula and no abelian varieties. Frobenius occurs in commutative
algebra and field theory (perfect fields and closures, `p`-bases, separability,
discrete valuation rings, universal homeomorphisms) and in algebraic geometry, chiefly
in the boundedness step of resolution of surfaces and in the relative Frobenius of a
smooth morphism as an iterated `α_p`-cover (`Crystalline/FrobeniusAlphaPCoverSmooth`).
None of these is a Frobenius action on étale cohomology.
