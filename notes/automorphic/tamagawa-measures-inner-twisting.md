# Tamagawa measures, covolumes of centralizers and invariance under inner twisting

Kottwitz writes the geometric side of the trace formula for the similitude groups of simple
Shimura varieties as `∑_γ τ(G_γ) O_γ(f)`. Passing to stable orbital integrals needs the equality
`τ(I) = τ(I₀)` of Tamagawa numbers for inner forms `I` of a centralizer `I₀`. This page fixes the
measures that enter, and how the invariance is formulated and proved.

- §1 recalls the Tamagawa measure of a connected reductive group over a number field.
- §2 relates it to the covolumes `vol(Γ_γ \ C_γ)` of `HarrisKottwitzGeometricSide`.
- §3 defines compatible measures through trace forms.
- §4 states the invariance in general and for the class of unitary similitude groups that
  occur as centralizers, and gives the reason why the formal statement takes the class form.
- §5 compares three routes of proof and chooses one.

This page contains no Lean. The adelic measure modules named in §1.5 work with an arbitrary
Haar measure, and none of them defines the Tamagawa measure of a group.

Statements marked *derived* are short arguments given on this page. Everything else is cited
with printed pages from the sources listed at the end. One result is quoted at second hand:
Chernousov's (1989) proof of the Hasse principle for groups of type `E₈`, through PRR, p. 317;
it is not checked against Chernousov's paper here.

## Related notes

- The quotient `[G] = A_G G(F) \ G(𝔸_F)`, its measures and finite volume.
  [Construction, measure and reduction for the general reductive quotient](l1-reductive-quotient-measure-coverage.md)

## 1. The Tamagawa measure of a connected reductive group

Let `F` be a number field, `G` a connected reductive group over `F`, `d = dim G`, and `ω` a
nonzero left-invariant differential form of degree `d` on `G`, defined over `F`.

### 1.1 Local measures

At every place `v`, `ω` induces a Haar measure `|ω|_v` on `G(F_v)` (PRR, p. 315, citing their
Theorem 3.71). Replacing `ω` by `cω` with `c ∈ F^×` changes the local measures by `|c|_v`.
By the product formula the global measure below does not depend on `ω` (PRR, p. 315). PRR build
the local measures from the measures of their Theorem 3.71. This page fixes a different
convention, which it uses throughout: the local additive measures are the self-dual measures for
a nontrivial character of `𝔸_F / F`, so that `𝔸_F / F` has volume one.

For the additive group, the Library proves this normalization:
`Langlands.Global.Hecke.mixedGaussianConst_mul_covolume_mul_prod_latticeMass` takes self-dual
local Haar measures for characters satisfying the additive product formula. It shows that the
archimedean Gaussian constant, the covolume of an ideal lattice and the finite local lattice
masses multiply to one.

### 1.2 Convergence factors

`G(𝔸_F)` is the restricted product of the `G(F_v)` with respect to the `G(𝒪_v)` for a model of
`G`, and `∏_v |ω|_v(G(𝒪_v))` need not converge. One chooses convergence factors `λ_v > 0` at
the finite places so that `∏_v λ_v |ω|_v(G(𝒪_v))` converges absolutely, for example
`λ_v = |ω|_v(G(𝒪_v))⁻¹`. The product `∏_v λ_v |ω|_v` is then a Haar measure on `G(𝔸_F)`,
called the Tamagawa measure for these factors (PRR, p. 315). The factors can be chosen
canonically. For semisimple `G` they are not needed: one may take `λ_v = 1` (PRR, p. 316, citing
Weil 1982, Appendix 2).

(Ono, Appendix 2 to Weil 1982, §1, pp. 114–115; Sansuc 1981, (10.2.1), p. 74; for tori Ono
1963, §3.2, pp. 55–56.) For reductive `G`, let `σ_G` be the representation of
`Gal(F̄/F)` on `V = X^*(G) ⊗ ℚ`, and `r` the rank of `X^*(G)_F`. With
`L_v(s, σ) = det(1 − q_v^{-s} σ(Frob_v) | V^{I_v})⁻¹`, the canonical factors are
`λ_v = L_v(1, σ_G)`, so that `λ_v |ω|_v(G(𝒪_v)) → 1`. The product is divided by the leading
coefficient `ρ_G = lim_{s→1} (s − 1)^r L(s, σ_G)` of the Artin `L`-function
`L(s, σ_G) = ∏_{v finite} L_v(s, σ_G)`. Sansuc's (10.2.1) also multiplies by `|Δ_F|^{−dim G / 2}`,
`Δ_F` the discriminant of `F`; that is for the standard local additive measures. *Derived*: with
the self-dual measures of this page the factor is already in the local measures, since the
self-dual measure gives `𝒪_v` the volume `N(𝔡_v)^{−1/2}` (`𝔡_v` the local different) and
`∏_v N(𝔡_v) = |Δ_F|`. For split `𝔾_m`, for example,
`|dx/x|_v(𝒪_v^×) = 1 − q_v^{-1} = L_v(1)⁻¹`. Only one property of this normalization is used here.
Inner forms have the same `σ_G`, because inner automorphisms act trivially on the torus
`G / G^der`, so they receive the same convergence factors. Every comparison in §§3–5 is
therefore independent of the normalization chosen.

### 1.3 The norm-one group and the quotient by `A_G(ℝ)⁰`

`G(𝔸_F)¹` is the intersection of the kernels of `|χ|_𝔸` over `χ ∈ X^*(G)_F` (PRR, p. 318).

**Theorem 5.24 (PRR, pp. 318–321).** For connected `G`:

- `G(𝔸_F)¹` is unimodular;
- `G(F) \ G(𝔸_F)¹` has finite invariant volume;
- the quotient is compact exactly when the semisimple part of `G` is anisotropic over `F`.

PRR reduce the theorem to `F = ℚ` by restriction of scalars (pp. 318–319).

For `G` over `ℚ`, Arthur (AEK, pp. 15–16) writes `A_G` for the split component of the centre and
`a_G = Hom(X(G)_ℚ, ℝ)`, and defines `H_G : G(𝔸) → a_G` by `⟨H_G(x), χ⟩ = log |x^χ|`. Then
`G(𝔸) = G(𝔸)¹ × A_G(ℝ)⁰` with `G(𝔸)¹ = ker H_G`.

PRR (p. 321) define a canonical measure on `G(𝔸)¹`, and call the volume of
`G(F) \ G(𝔸)¹` the Tamagawa number `τ(G)`. This measure is the
quotient of the Tamagawa measure of `G(𝔸)` by the Haar measure on `a_G` for which the lattice
`Hom(X^*(G)_F, ℤ)` has covolume one (Ono, Appendix 2 to Weil 1982, §1, p. 115: `G_A / G_A¹` is
identified with `ℝ^r`, `r` the rank of the `F`-rational characters, and given its usual
measure; Sansuc 1981, (10.2.2)–(10.2.3), p. 74). Equivalently, `τ(G) = vol(A_G(ℝ)⁰ G(ℚ) \ G(𝔸))`, with
the measure on `A_G(ℝ)⁰` transported from `a_G` by `H_G`.

### 1.4 Values and formulas

- `τ(SL₂/ℚ) = 1` (PRR, Example 5.23, p. 316).
- **Ono's isogeny formula** (PRR, p. 317) reduces the semisimple case to simply connected
  groups.
- **Weil's conjecture** says that `τ(G) = 1` for simply connected `G`. PRR (p. 317) give its
  history:
  - Weil (1961, 1964) proved it for many classical groups.
  - Mars (1969, 1971) computed it for the unitary groups of type `A_n`, completing the
    classical groups.
  - Langlands (1966) proved it for Chevalley groups, and Lai (1976, 1980) for quasi-split
    groups.
  - Kottwitz (1988) proved it in general, modulo the Hasse principle for groups of type `E₈`.
  - Chernousov (1989) proved that Hasse principle.
- **Ono's formula for tori** (PRR, p. 321): `τ(T) = |H¹(F, X(T))| / |Ш(T)|`. Sansuc (1981)
  extends it to connected groups through the Picard module (PRR, p. 321).
- **Kottwitz's formula**: `τ(G) = |π₀(Z(Ĝ)^Γ)| / |ker¹(F, Z(Ĝ))|` for connected reductive
  `G` (Kottwitz 1988, introduction, p. 629, for `G` whose simply connected cover of the derived
  group has no `E₈` factors). Labesse (1999, Corollaire 1.7.4, p. 39) recalls it from Kottwitz 1984 and 1988. Both
  factors depend only on `Z(Ĝ)` with its Galois action, which inner forms share, so the
  formula implies the invariance of §4.1.
- **Kottwitz 1986.**
  - §9.4, p. 393: the relative Tamagawa number is `τ₁(G) = τ(G)/τ(G_sc)`.
  - §9.3, p. 393: Kottwitz assumes Weil's conjecture for groups of smaller dimension. He notes
    that it is known for quasi-split groups and that what remains is invariance under inner
    twists, which "one hopes ... can be proved during the stabilization of the full trace
    formula".
  - §9.6, p. 394: for an inner twist `I` of `I₀`, `τ(I) = τ(I₀)` follows from Weil's
    conjecture, because the relative Tamagawa numbers of `I` and `I₀` are equal.

### 1.5 In the Library

- `Langlands.Global.AdelicGroupPoints.rationalQuotientHaarMeasure` and
  `normOneRationalQuotientHaarMeasure` (`Langlands/Global/AdelicGroupHaarMeasure.lean`) are the
  quotients of a given full and a given norm-one adelic Haar measure by the rational points.
- `Langlands.Global.RestrictionSplitCentre.CanonicalQuotient` and `canonicalMeasure`
  (`Langlands/Global/AdelicRestrictionSplitCentreCanonical.lean`) give the quotient
  `A_G G(F) \ G(𝔸_F)` of Getz–Hahn with its measure.
- The algebraic side of invariant forms is `Langlands.GroupScheme.cotangentAtIdentity`, the
  cotangent sheaf at the identity of a group scheme, with the identity-jet determinant lines
  of `Langlands/GroupScheme/IdentityJetDeterminantLine.lean`. No module attaches a Haar measure
  on `G(F_v)` to a top-degree form.

## 2. The covolumes of the geometric side

`Langlands/Shimura/PEL/HarrisKottwitzGeometricSide.lean` sets up the following.

- **The quotient.** For the similitude group `G` of an involution `σ` of a finite-dimensional
  `ℚ`-algebra, `QuotientPoints σ = G₁ × G(𝔸_f)` realizes the quotient of `G(𝔸)` by the
  positive real scalars. Here `G₁` is the slice `|ν| = 1` of `G(ℝ)`. In the Harris CM setting
  these scalars are `A_G(ℝ)⁰`.
- **The centralizers.** For `γ ∈ G(ℚ)`, `C_γ = centralizer σ γ` is the centralizer of the image
  of `γ`, and `Γ_γ = rationalCentralizer σ γ` is its intersection with the image of `G(ℚ)`.
- **The geometric side.** `GeometricSide.value` is the finite sum
  `∑_γ vol(Γ_γ \ C_γ) O_γ(f)` for supplied representatives and measures. Each term does not
  depend on the Haar measure chosen on `C_γ`: rescaling that measure rescales the volume and
  the orbital integral inversely.

`C_γ` is `(G_γ(ℝ) ∩ G₁) × G_γ(𝔸_f)`, that is, `G_γ(𝔸) / A_G(ℝ)⁰`. In the Harris CM setting
with `A` a division algebra, `G / A_G` is anisotropic, so `A_{G_γ} = A_G` and `C_γ ≅ G_γ(𝔸)¹`. With the Tamagawa
measure of §1.3 the covolume is `τ(G_γ)`, and `GeometricSide.value` is Kottwitz's
`∑_γ τ(G_γ) O_γ(f)` (Kottwitz 1992, (4.1), p. 660).

The passage to stable orbital integrals (Kottwitz 1986, (9.6.1)–(9.6.5), pp. 394–395; Kottwitz
1992, Lemma 4.1, p. 660) groups the rational classes `γ` inside one stable class `γ₀`. The
centralizer `I_γ` is an inner form of `I₀ = I_{γ₀}`.

- **Measures.** The measure on `C_γ` is chosen compatible (§3) with the one on `C_{γ₀}`, and the
  orbital integral `O_γ` is formed with that same measure.
- **Invariance.** §4 makes `vol(Γ_γ \ C_γ) = vol(Γ_{γ₀} \ C_{γ₀})`, and the inner sum becomes a
  single covolume times a sum of orbital integrals.

The same convention is already used at the real place. In `HarrisKottwitzRealTests`, the
structures `OrbitalMeasures`, `CompactFormMeasure` and `StableClassMeasures` carry Haar measures
on the real centralizers and on a compact inner form. All of them are normalized by
`HasTraceDensity`, with one common constant `StableClassMeasures.densityScale`.

This page fixes these covolumes, with the measures of §3, for both the Lefschetz side (the
count of fixed points of Hecke correspondences) and the trace-formula side. With the Tamagawa
normalization they are `τ(I_γ)` on both sides. The invariance statement says that they are
constant on a stable class.

## 3. Compatible measures

### 3.1 Kottwitz's notion (Kottwitz 1988, §1, p. 631)

Let `ψ : G → G'` be an inner twist, an isomorphism over `F̄` with `ψ⁻¹ ∘ ᵗψ` inner for every
`t ∈ Gal(F̄/F)`. Invariant top forms `ω` on `G` and `ω'` on `G'` over `F` correspond when
`ω = ψ^*ω'`. Their local measures `|ω|_v` and `|ω'|_v` are then called compatible. With the
common convergence factors of §1.2, the global products are compatible Tamagawa measures.

*Derived*: `ψ^*ω'` is `F`-rational for every `F`-rational `ω'`.

1. `det ∘ Ad` is a character of `G`. It is trivial on the centre and on `G^der`, so it is
   trivial.
2. Hence `ᵗ(ψ^*ω') = (ψ ∘ Ad u)^*ω' = det(Ad u) · ψ^*ω' = ψ^*ω'`.

Arthur uses the same device in (24.4) (AEK, p. 160). The volume in `χ(M_γ)` "is taken with
respect to the inner twist of a chosen Haar measure on `M_γ(𝔸_fin)`".

### 3.2 Trace forms

Let `Φ` be a nondegenerate symmetric bilinear form on `𝔤 = Lie G` over `F`, invariant under
`Ad G(F̄)`. Let `dX_{Φ,v}` be the self-dual Haar measure on `𝔤(F_v)` for
`(X, Y) ↦ ψ_v(Φ(X, Y))`. Let `dg_{Φ,v}` be the Haar measure on `G(F_v)` whose density at the
identity equals `dX_{Φ,v}`. At real places the density is read through the exponential map. At
finite places it is read on small lattice boxes, where the exponential map preserves volumes.

*Derived*:

- (a) For an `F`-basis `e` of `𝔤`, let `ω_e` be the invariant form equal at the identity to the
  wedge of the dual basis, and `disc_e Φ = det Φ(e_i, e_j)`. Then
  `dg_{Φ,v} = |disc_e Φ|_v^{1/2} |ω_e|_v`.
- (b) By the product formula `∏_v |disc_e Φ|_v^{1/2} = 1`. With the convergence factors of
  §1.2, `∏_v dg_{Φ,v}` is therefore the Tamagawa measure.
- (c) Suppose `dψ` carries `Φ` to `Φ'`, as it does when both are restrictions of one trace form
  that inner automorphisms preserve. Write `dψ(e) = A e'`. Then
  `disc_e Φ = (det A)² disc_{e'} Φ'` and `ψ^* ω_{e'} = det(A) ω_e`, where `det A ∈ F` by the
  argument of §3.1. Hence `ψ^* dg'_{Φ',v} = |disc_{e'} Φ'|_v^{1/2} |det A|_v |ω_e|_v = dg_{Φ,v}`,
  so `dg_{Φ,v}` and `dg'_{Φ',v}` are compatible at every place.

### 3.3 Agreement with the local conventions of the Library

- **Unit groups of central simple algebras.** For a central simple algebra `B` of degree `n`
  over a non-archimedean local field, `dx` is self-dual for `ψ ∘ Trd`, and
  `dg = |Nrd g|^{-n} dx` is `Langlands.HarmonicAnalysis.UnitConjugation.reducedTraceUnitHaar`.
  On a box `1 + 𝔭^k M_m(𝒪_D)` one has `dg = dx`, so this is `dg_Φ` for `Φ(X, Y) = Trd(XY)`.
  By §3.2(c) these measures are compatible across the inner forms of `GL_n`.
- **The centre.** It is common to all inner forms and carries one Haar measure.
- **Real places.** `HasTraceDensity` in `Langlands.Shimura.KottwitzReal` compares the Haar
  measure of an exponential box with `√|det Gram|` of the form `∑_τ Re Tr(X_τ Y_τ)`, which is a
  fixed positive multiple of the trace form. Measures with a common density constant are
  compatible by §3.2(c).

## 4. The invariance statement

### 4.1 General form

Let `G` and `G'` be connected reductive groups over a number field `F` and `ψ : G → G'` an
inner twist. Take compatible Tamagawa measures (§3.1). Then
`vol(G(F) \ G(𝔸_F)¹) = vol(G'(F) \ G'(𝔸_F)¹)`, that is, `τ(G) = τ(G')`.

This is a theorem. It follows from Kottwitz's formula (Kottwitz 1988, p. 629; §1.4), which rests
on Weil's conjecture, proved by Kottwitz (1988) modulo the Hasse principle and completed by
Chernousov's (1989) proof of the Hasse principle for groups of type `E₈` (PRR, p. 317). Arthur (AEK, p. 163,
Remark 1) states the same invariance for `a_G(1) = vol(G(F) \ G(𝔸)¹)`.

### 4.2 The class of centralizers

**Data.**

- `K` is a number field with an automorphism `ι` of order two, and `K⁺ = K^ι`.
- `B` is a central simple `K`-algebra of degree `n`, and `σ` an involution of `B` with
  `σ|_K = ι`, that is, of the second kind.
- `I = GU(B, σ)` is the `ℚ`-group with `I(R) = {g ∈ (B ⊗ R)^× : σ(g) g ∈ R^×}`.
- `h` is a `σ`-symmetric unit of `B`, and `σ_h(x) = h⁻¹ σ(x) h`. Then `σ_h` is again of the
  second kind, and `I' = GU(B, σ_h)`.

*Derived*: `I'` is an inner twist of `I`.

1. Over `ℚ̄` there is `d ∈ (B ⊗ ℚ̄)^×` with `σ(d) d = h`.
2. `ψ = Ad(d⁻¹)` maps `I` onto `I'`.
3. For every `t`, `d · ᵗd⁻¹` lies in `U(B, σ)(ℚ̄)`, because `h` is rational.

**Why the class suffices.** In the Harris setting, `G = GU(D, ∗)` with `D` a central division
algebra over a CM field and `∗` of the second kind.

- For semisimple `γ ∈ G(ℚ)`, the centralizer is `GU(Z_D(γ), ∗)`. Here `Z_D(γ)` is a central
  division algebra over the field `L = F[γ]`, and `∗` is of the second kind on `L`, since
  `γ^∗ = ν(γ) γ⁻¹ ∈ L`.
- For `γ'` stably conjugate to `γ`, Skolem–Noether gives `d ∈ D^×` with `γ' = d γ d⁻¹`.
  Then `h = d^∗ d` is a `∗`-symmetric unit of `Z_D(γ)`, and `Ad(d⁻¹)` identifies
  `I_{γ'}` with `GU(Z_D(γ), ∗_h)` over `ℚ`.

So every centralizer in a stable class is `GU(B, σ_h)` for one pair `(B, σ)`.

**Lie algebras.** The Lie algebras are `𝔤 = {X ∈ B : X + σX ∈ ℚ}` and
`𝔤' = {X : X + σ_h X ∈ ℚ}`. Take `Φ(X, Y) = Tr_{K/ℚ} Trd(XY)` on `B`.

*Derived*: `Φ` is nondegenerate on `𝔤`. It is nondegenerate on `B`, the symmetric and skew
elements are orthogonal under it, and `𝔤 = ℚ · 1 ⊕ Skew_σ` with `Φ(1, 1) = n [K : ℚ] ≠ 0`.
`Ad(d⁻¹)` preserves `Φ`, so §3.2(c) applies.

**Compatibility in the class form.** It is expressed without local measures or differential
forms. Haar measures `μ = μ_∞ ⊗ μ_f` on `I(𝔸) = I(ℝ) × I(𝔸_f)` and `μ' = μ'_∞ ⊗ μ'_f` on
`I'(𝔸)` are compatible when the following hold.

- **(R)** At the real place, `μ_∞` and `μ'_∞` have the same density at the identity with respect
  to `Φ`. The density is measured, as in `HasTraceDensity`, on exponential boxes in
  `𝔤(ℝ) ⊂ B ⊗ ℝ` against `√|det Gram Φ|`.
- **(F)** At the finite places, fix a `σ`-stable order `Λ ⊂ B` and put
  - `K_N = I(𝔸_f) ∩ Λ̂^× ∩ (1 + NΛ̂)`, the principal congruence subgroup: the `g ∈ I(𝔸_f)`
    with `g − 1` and `g⁻¹ − 1` in `NΛ̂`, that is, the kernel of
    `I(𝔸_f) ∩ Λ̂^× → (Λ / NΛ)^×`;
  - `L_N = 𝔤(𝔸_f) ∩ NΛ̂`;
  - `K'_N` and `L'_N` likewise for `I'`.

  `K_N` is a compact open subgroup of `I(𝔸_f)`. At a prime `p ∤ N` its component is the group
  `K_p = I(ℚ_p) ∩ Λ_p^×`, and at `p | N` it is `I(ℚ_p) ∩ (1 + NΛ_p)`. Then (F) asks
  `μ_f(K_N) · vol(L'_N) = μ'_f(K'_N) · vol(L_N)` for all `N` divisible by some `N₀`,
  where `vol` is the self-dual measure of `ψ_f ∘ Φ` for the standard character `ψ_f` of `𝔸_f`.

*Derived*: **Local exponential and volume lemma.** Let `B_p` be a finite-dimensional unital
`ℚ_p`-algebra with a `ℚ_p`-linear involution `σ` and let `Λ_p` be any `ℤ_p`-order.
Give `I(ℚ_p)` a Haar measure `μ_p` and `𝔤_p = {X : X + σX ∈ ℚ_p · 1}` an additive
Haar measure `dX`. For `v_p(N)` sufficiently large, `exp` and `log` are inverse
bijections between `L_{N,p}(Λ_p) = 𝔤_p ∩ NΛ_p` and
`K_{N,p}(Λ_p) = I(ℚ_p) ∩ (1 + NΛ_p)`. There is a constant `c_p` determined by
`μ_p` and `dX`, independent of the order, with
`μ_p(K_{N,p}(Λ_p)) = c_p · vol_{dX}(L_{N,p}(Λ_p))`.

The power series are inverse on sufficiently small lattices in the algebra. If
`X + σX = c · 1`, the two summands commute, so
`σ(exp X) exp X = exp(c) · 1`. Conversely `σ(g)g` is scalar for a similitude `g`,
so `σ(g)` and `g` commute and their logarithms sum to a scalar near the identity.
The pullback of a local invariant volume by `exp` has a continuous nonvanishing
Jacobian at zero. Its absolute value is constant on a sufficiently small
neighborhood, where it equals the density at the identity. Both orders and
involutions can use the lemma with thresholds chosen separately.

*Derived*: (F) holds if and only if `μ_f` and `μ'_f` are compatible. That is, they factor as
`⊗_p μ_p` and `⊗_p μ'_p` with `μ_p` and `μ'_p` compatible at every `p`, meaning that they have
the same density at the identity with respect to `dX_{Φ,p}`. For given factorizations, (F) says
that the product over `p` of the local density ratios is `1`.

- Fix factorizations, and let `r_p` be the ratio of the density of `μ'_p` at the identity to
  that of `μ_p`. Normalize so that `μ_p(K_p) = μ'_p(K'_p) = 1` for almost all `p`; then
  `r_p = 1` for almost all `p` by the next point.
- For almost all `p` there is `e ∈ Λ_p^×` with `σ(e) e = h`. Then `Ad(e⁻¹)` is a
  `ℚ_p`-isomorphism `I_p → I'_p` that preserves `Φ` and, for every `N`, carries `K_{N,p}` and
  `L_{N,p}` to `K'_{N,p}` and `L'_{N,p}`. Call these primes good. At a good prime the local
  factor `μ'_p(K'_{N,p}) / vol(L'_{N,p})` is `r_p` times `μ_p(K_{N,p}) / vol(L_{N,p})`.
- Choose `N₀` divisible by a sufficiently high power of each prime outside the good set.
  At such a prime the local lemma applies to both groups whenever `N₀ | N`. With the
  trace-form additive measures the constants are the two densities at the identity,
  so the local factor is `r_p`.
- Hence the two sides of (F) differ by the factor `∏_p r_p`, for every `N` with `N₀ | N`. So
  (F) holds exactly when `∏_p r_p = 1`. This is the case exactly when the local measures can be
  rescaled, by constants whose product is `1`, so that `r_p = 1` at every `p`.

*Derived*: the formal statement uses a squared form of (F) expressed through the integral
Lie lattices. Put `M_N(Λ) = 𝔤 ∩ NΛ` inside `B`. The quotient `NΛ / M_N(Λ)` embeds in the
rational vector space `B / 𝔤`, so it is finitely generated and torsion-free. Thus `M_N(Λ)`
is a direct summand of `NΛ`. It spans `𝔤` over `ℚ` by clearing denominators. A complementary
summand spans a complementary rational subspace, and extending that decomposition to `ℚ_p`
gives `M_N(Λ) ⊗_ℤ ℤ_p = 𝔤_p ∩ NΛ_p`. In particular `L_N` is the completion of `M_N(Λ)`.
The same argument gives the integral lattice `M'_N(Λ)` for `I'`.

The self-dual measure of `ψ_f ∘ Φ` gives the completion of a lattice with `ℤ`-basis
`(v_i)` the volume `|det (Φ(v_i, v_j))|^{-1/2}`. Thus the squared form of (F) is
`μ_f(K_N)² · |det Gram(M_N(Λ))| = μ'_f(K'_N)² · |det Gram(M'_N(Λ))|`.
The formal statement uses the regular trace `Tr_{B/ℚ}` for the Gram matrices. On `B` this
is a fixed multiple of `Φ`, and `𝔤` and `𝔤'` have the same dimension, so both sides
change by the same factor.

*Derived*: **Independence of the finite expression from the order.** Fix `I = GU(B, σ)`, a Haar
measure `μ_f` on `I(𝔸_f)` and two orders `Λ₁` and `Λ₂` in `B`. The orders can be
arbitrary full `ℤ`-lattices that are subrings. There is `N₀ > 0` such that for every
positive multiple `N` of `N₀`, and for any `ℤ`-bases of the indicated Lie lattices,
the following equality holds with the regular trace on `B`.

`μ_f(K_N(Λ₁))² · |det Gram(M_N(Λ₁))| = μ_f(K_N(Λ₂))² · |det Gram(M_N(Λ₂))|`.

The two completed orders agree away from finitely many primes. At each remaining
prime choose the exponent of `p` in `N₀` so that the local lemma applies to both
orders. The local density constants `c_p` cancel. By the completion calculation
above, the second-to-first subgroup volume ratio is the product of the
second-to-first additive volume ratios of the completions of `M_N(Λ_i)`. Each is
the generalized index of the corresponding pair of lattices.
For lattice indices the Library has `Langlands.Algebra.PadicLattice.norm_card_quotient_range` and
`Langlands.BushnellKutzko.indexRatio`. If the columns of `C` express the second
integral basis in the first, the volume ratio at `p` is
`|det C|_p`. The product formula gives `∏_p |det C|_p = |det C|_∞⁻¹`.
The second Gram determinant is the first multiplied by `(det C)²`, yielding
the displayed identity. The same derivation works with a degenerate trace form
by using an arbitrary additive Haar measure on `𝔤_p`.

**Statement (class form).** Suppose `μ` and `μ'` are compatible in this sense, and
`A(ℝ)⁰ = ℝ_{>0}` (the positive scalars, the split component of the centre of both groups)
carries one Haar measure. Then
`vol(A(ℝ)⁰ I(ℚ) \ I(𝔸)) = vol(A(ℝ)⁰ I'(ℚ) \ I'(𝔸))`.

In the Harris setting the two sides are the covolumes `vol(Γ_γ \ C_γ)` and
`vol(Γ_{γ'} \ C_{γ'})` of §2.

### 4.3 Why the formal statement takes the class form

The general form of §4.1 needs two things.

- It needs the measure `|ω|_v` on `G(F_v)` attached to an invariant top form. That requires
  analytic charts of `G(F_v)` at the `p`-adic places, or an inverse function theorem for
  polynomial maps over local fields, and the change of variables in them.
- It needs the transport of top forms along an inner twist defined only over `F̄_v`.

The Library has the algebraic determinant line (§1.5), but no measure attached to a form.

The class form needs only algebra units, their exponential map and trace forms. The Library
already uses all of them: `HasTraceDensity` at the real place, and `reducedTraceUnitHaar` with
self-dual lattice measures at the finite places. Every centralizer that the pseudo-stabilization
of the Harris trace formula meets lies in the class (§4.2). The class form is therefore the
statement this page plans, beside the adelic quotient measures of `Langlands/Global`, since
nothing in it depends on Shimura data.

## 5. Routes of proof

### R1. Kottwitz 1988, through Arthur's trace formula

Arthur (AEK, p. 163, Remark 1) says that Kottwitz matched the terms with `M = G` and `γ = 1` in
the fine geometric expansion (22.9) for two groups related by inner twisting, following a
suggestion of Jacquet–Langlands, §16.

**Cost.** Arthur's trace formula for quotients that need not be compact, its fine geometric
expansion, and the comparison of unipotent terms. The Library's
`Langlands.TraceFormula.groupSchemeCompactQuotientTraceFormula` assumes a compact quotient and
does not cover them. Prohibitive.

### R2. The compact-quotient trace formula

For `B` a division algebra, `I` and `I'` are anisotropic modulo `A`.

- Unipotent elements of `B^×` are trivial, so the semisimple part of `I` is anisotropic.
- The rational characters of `I` have rank one. They are generated up to finite index by the
  multiplier, so `A` is the group of scalars `𝔾_m`.

So `A(ℝ)⁰ I(ℚ) \ I(𝔸)` is compact (PRR, Theorem 5.24), and
`groupSchemeCompactQuotientTraceFormula` applies to both groups. Isolating
`vol · f(1)` requires test functions on `I(𝔸)` and `I'(𝔸)` with `f(1) = f'(1)`, matching orbital
integrals at every non-central rational element, and equal spectral sides. That is the
comparison of the two trace formulas, and Kottwitz 1986 (§9.3, p. 393) expects it to come out of
the stabilization of the full trace formula by induction on dimension.

**Cost.** Transfer and stabilization for unitary similitude groups and their endoscopic
groups, which is the machinery the invariance is meant to feed, and more of it.

### R3. Explicit computation by fibration (chosen)

Let `I^der = Res_{K⁺/ℚ} SU(B, σ)`, a simply connected group. The map `g ↦ (Nrd g, σ(g) g)`
identifies `I / I^der` with the torus `D = {(x, c) ∈ Res_{K/ℚ} 𝔾_m × 𝔾_m : x ι(x) = c^n}`. The
same torus is the quotient of `I'`, because `Nrd(σ_h(g)) = ι(Nrd g)`.

1. **Fibration** (Sansuc 1981, Proposition 10.4, p. 74; *derived* in the form used). For an
   exact sequence `1 → G' → G → G'' → 1` of connected reductive groups, Sansuc's (10.4.1) reads
   `τ(G') τ(G'') / τ(G) = ind(μ) · #(coker î_F)`, where `î_F` restricts `F`-rational characters
   from `G` to `G'` and `ind(μ)` is the order of `G''(𝔸) / j(G(𝔸)) G''(F)` divided by that of
   `(G''(F) ∩ j(G(𝔸))) / j(G(F))`. For `G' = I^der` the cokernel is trivial, and the Hasse
   principle for `I^der` makes the second order one (Sansuc's Lemme 10.3 (iii), p. 74). So
   `τ(I) = τ(I^der) τ(D) [D(𝔸) : D(ℚ) · im I(𝔸)]⁻¹`. The inputs are these.
   - `H¹(ℚ_p, I^der) = 1` at every finite place. This is Kneser's theorem for simply connected
     groups over `p`-adic fields, and it makes `I(ℚ_p) → D(ℚ_p)` onto.
   - `I^der` satisfies the Hasse principle, so `D(ℚ) ∩ im I(𝔸) = im I(ℚ)`.
   - The Tamagawa measures of `I^der`, `I` and `D` are compatible along the sequence (step 2
     of Sansuc's proof of Proposition 10.4, p. 75).

   *Derived*: the index is one. This is the argument of Sansuc's proof of Corollaire 10.5
   (p. 77).
   - `im I(𝔸)` is an open subgroup of `D(𝔸)` (Sansuc's Lemme 10.3 (i), p. 74), and it contains
     `D(ℚ_p)` at every finite place by Kneser's theorem. Being open, it contains `D(ℤ_p)` for
     almost all `p`, so it contains `D(𝔸_f)`.
   - `I(ℝ) → D(ℝ)` is a submersion, so its image is an open subgroup of `D(ℝ)`, a union of
     components. `D(ℚ)` is dense in `D(ℝ)` (the density used in Sansuc's proof), so it meets
     every coset of that subgroup, and `D(ℚ) · im I(ℝ) = D(ℝ)`.
   - Together, `D(ℚ) · im I(𝔸) = D(𝔸)`.

   The image of `I(ℝ)` need not be all of `D(ℝ)`. At a real place `v` of `K⁺` that splits in `K`,
   with places `w` and `w̄` of `K` above it, the factor of `I(ℝ)` attains every point when
   `B ⊗_K K_w ≅ M_n(ℝ)`. When `B ⊗_K K_w ≅ M_{n/2}(ℍ)`, which needs `n` even, it attains only the
   points with `x_w > 0`, since `Nrd > 0` on `GL_{n/2}(ℍ)`. Rational points reach the missing
   components: for `y ∈ Kˣ`, the point `(y/ι(y), 1)` lies in `D(ℚ)`, and its coordinate `x_w`
   has the sign of `N_{K/K⁺}(y)` at `v`. At a real place of `K⁺` that is complex in `K`, the
   factor of `I(ℝ)` is a `GU(p, q)`, which has negative multipliers only when `p = q`. For even
   `n`, the point `(1, −1) ∈ D(ℚ)` has negative multiplier.
2. **The torus cancels.** `D` is the same for `I` and `I'`. Compatible measures on `I` and `I'`
   induce compatible measures on `I^der` and `I'^der`, and the same measure on `D`.
3. **Weil's conjecture for outer type `A`.** `τ(SU(B, σ)) = τ(SU(B, σ_h)) = 1`. Since `K` is a
   field, `SU(B, σ)` is a simply connected group over `K⁺` of outer type `²A_{n−1}`, and Mars
   (1969, Theorem, p. 557) proves: "The Tamagawa number of any simply connected algebraic group
   of type `²A_n` defined over an algebraic number field equals 1." Restriction of scalars from
   `K⁺` to `ℚ` does not change `τ`: Weil (1982, Theorem 2.3.2, p. 22) matches the convergence
   factors and Tamagawa measures of a group and of its restriction of scalars. Weil's computation for
   `SL₁` of a division algebra is the inner-type analogue and is not needed here.

**Library inputs.** `Langlands.CentralSimple.numberFieldLandherr` proves Landherr's theorem
(`NumberFieldLandherrStatement`): a symmetric unit that has the form `x τ(x)` at every place
has that form globally. This is the Hasse principle for `H¹` of the unitary group of an
involution of the second kind. Passing from the unitary group to `SU` is part of step 1.

**Cost.**

- Step 1 is moderate. It needs the measure theory of an exact sequence of adelic groups, which
  extends the quotient integration that the Library uses for `[G]`, Kneser's local vanishing
  for `SU`, and the Hasse principle for `SU`.
- Step 2 is small.
- Step 3 is large: Mars's computation by Weil's method. It is the single deep input, and it
  does not involve the trace formula.

**Choice.** This page chooses R3 for the class form of §4.2. R1 needs Arthur's trace formula
for non-compact quotients. R2 would duplicate the stabilization whose geometric side the
invariance enters. R3 isolates the analytic difficulty in one classical computation for one
family of simply connected groups, and the torus factor cancels, so Ono's torus formula is not
needed.

## 6. Euler–Poincaré measures and Kottwitz's sign

Kottwitz 1983 defines a sign `e(G) = ±1` for connected reductive `G` over a local field:

- its local properties (1)–(7) are on p. 295;
- at real places `e(G) = (−1)^{q(G*) − q(G)}` (pp. 295–296);
- over a number field `∏_v e(G_v) = 1` (Proposition, p. 297).

Kottwitz (1988, Theorem 1, p. 631) relates the sign to Serre's Euler–Poincaré measures: for a
`p`-adic group `G` with an anisotropic maximal torus (that is, with anisotropic connected centre)
and an inner form `H` of `G`, the signed Euler–Poincaré measures `(−1)^{q(G)} μ_G` and
`(−1)^{q(H)} μ_H` are compatible in the sense of §3.1. Here `q(G)` is the `F`-rank of the
derived group, and `(−1)^{q(G)}` is the sign of `μ_G` (Kottwitz 1988, p. 631). Route R3 uses no
Euler–Poincaré measures. The sign enters the pseudo-stabilization only through the local signs
`e(I_v)` and their product formula.

## Sources

- V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. I,
  2nd ed. (2023), registered as `platonov-rapinchuk-rapinchuk-2023-algebraic-groups-number-theory-1`
  (printed page = PDF page − 16). Cited passages:
  - §5.3, pp. 315–321: Tamagawa measure, convergence factors, `τ(G)`, Example 5.23,
    Ono's formulas, Weil's conjecture and its history, `G_A^{(1)}`, Theorem 5.24, Sansuc.
- J. Arthur, *An introduction to the trace formula*, in Arthur–Ellwood–Kottwitz (eds.),
  *Harmonic Analysis, the Trace Formula, and Shimura Varieties* (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page = PDF page − 12 in
  Arthur's article). Cited passages:
  - pp. 15–16: `A_G`, `A_G(ℝ)⁰`, `a_G`, `H_G`, `G(𝔸)¹`;
  - p. 160: (24.4) and the inner twist of a chosen measure;
  - p. 163: Remark 1 on Kottwitz 1988.
- R. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
  `kottwitz-1986-elliptic-singular-terms`. Cited passages:
  - §9.1, p. 391: the canonical (Tamagawa) measure;
  - §§9.3–9.4, p. 393: Weil's conjecture assumption and the relative Tamagawa number;
  - §9.6, pp. 394–395: (9.6.1)–(9.6.5) and `τ(I) = τ(I₀)`.
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992), `kottwitz-1992-lambda-adic-simple-shimura`. Cited passage:
  - p. 660: (4.1) and Lemma 4.1.
- R. Kottwitz, *Sign changes in harmonic analysis on reductive groups*, Trans. AMS 278 (1983),
  `kottwitz-1983-sign-changes`. Cited passages:
  - pp. 295–297: the sign `e(G)` and its product formula.
- J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  `labesse-1999-cohomologie-stabilisation-changement-de-base`. Cited passage:
  - Corollaire 1.7.4, p. 39: Kottwitz's formula for `τ(G)`.
- R. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), 629–646,
  `kottwitz-1988-tamagawa-numbers` (printed page = PDF page + 627). Cited passages:
  - introduction, p. 629: Weil's conjecture without `E₈` factors and the formula for `τ(G)`;
  - §1, p. 631: compatible measures under inner twists, Theorem 1 and the sign of the
    Euler–Poincaré measure.
- T. Ono, *A short survey of subsequent research on Tamagawa numbers*, Appendix 2 to A. Weil,
  *Adeles and Algebraic Groups*, Progress in Math. 23 (1982), `weil-1982-adeles-algebraic-groups`
  (printed page = PDF page − 8). Cited passages:
  - Appendix 2, §1, pp. 114–115: `G_A¹`, the measure on `G_A / G_A¹ ≅ ℝ^r`, `ρ_G` and the local
    factors of the Artin `L`-function;
  - Weil's text, Theorem 2.3.2, p. 22: Tamagawa measures under restriction of scalars.
- T. Ono, *On the Tamagawa number of algebraic tori*, Ann. of Math. 78 (1963), 47–73,
  `ono-1963-tamagawa-number-tori` (printed page = PDF page + 45). Cited passage:
  - §3.2, pp. 55–56: (3.2.1)–(3.2.2), the Tamagawa measure of a torus.
- J.-J. Sansuc, *Groupe de Brauer et arithmétique des groupes algébriques linéaires sur un corps
  de nombres*, J. reine angew. Math. 327 (1981), 12–80, `sansuc-1981-groupe-de-brauer` (printed
  page = PDF page + 11). Cited passages:
  - §10.2, p. 74: (10.2.1)–(10.2.3), the Tamagawa measure and `τ(G)`;
  - Lemme 10.3 and Proposition 10.4, pp. 74–75: the formula (10.4.1) for an exact sequence;
  - Corollaire 10.5 and its proof, p. 77: the index is one when `H¹(k_v, G') = 0` at every finite
    place and `Ш(G') = 0`.
- J. G. M. Mars, *The Tamagawa number of ²A_n*, Ann. of Math. 89 (1969), 557–574,
  `mars-1969-tamagawa-number-2an` (printed page = PDF page + 555). Cited passage:
  - Theorem, p. 557: `τ = 1` for simply connected groups of type `²A_n`.
- Quoted through PRR, p. 317, and not checked against the original: V. Chernousov (1989), the
  Hasse principle for groups of type `E₈`.
