# The abstract simple trace formula weighted by a character

`Langlands.TraceFormula.AbstractSimpleWeightedTraceFormulaStatement` is a proposition
definition. It supplies no proof. The module also defines the weighted orbit function
`weightedOrbitFunction` and the weighted orbital integral `weightedOrbitalIntegral` that
appear in it.

It is the geometric side of the simple trace formula for the operator `R(f) ∘ M_ω`, for a
general locally compact group `G`, a discrete subgroup `Γ` and a continuous unitary character
`ω` of `G` trivial on `Γ`. Here `M_ω` is multiplication by `ω` on `L²(Γ \ G)`. The statement
says that the trace of `R(f) ∘ M_ω` is a finite sum of volumes times orbital integrals
weighted by `ω`, and that a conjugacy class contributes only if `ω` is trivial on its
centralizer. It contains no spectral side and no adelic group.

The setting is that of `Langlands.TraceFormula.AbstractSimpleTwistedTraceFormulaStatement`
(module `Langlands.TraceFormula.AbstractSimpleTwistedStatement`) with the automorphism
removed and the multiplication operator `M_ω` in place of the twist operator `I_θ`.

## Definitions

Let `δ ∈ G`. Write `C_δ = twistedCentralizer (MonoidHom.id G) δ`, the subgroup
`{x | x⁻¹ δ x = δ}`. By `twistedCentralizer_id` (module `Langlands.TraceFormula.TwistedOrbital`)
it is the centralizer `Subgroup.centralizer {δ}`. Write `C_δ \ G` for the Library's
`QuotientIntegration.LeftQuotient C_δ`, the space of cosets `C_δ * x`.

- `weightedOrbitFunction ω δ hω f : C_δ \ G → ℂ`, for `ω : G →* Circle`, a proof `hω` that
  `ω c = 1` for every `c ∈ C_δ`, and `f : G → ℂ`, is the function `x ↦ ω(x) f(x⁻¹ δ x)`
  descended to `C_δ \ G` with the Library's `QuotientIntegration.descend`
  (`Langlands/Group/LeftQuotient.lean`). It is well defined because, for
  `c ∈ C_δ`, `ω(c x) = ω(c) ω(x) = ω(x)` by `hω`, and `(c x)⁻¹ δ (c x) = x⁻¹ δ x`
  (`twistedConj_left_mul`). The simp lemma `weightedOrbitFunction_mk` records
  `weightedOrbitFunction ω δ hω f (C_δ x) = ω(x) f(x⁻¹ δ x)`. Here `Circle` is Mathlib's group
  of complex numbers of absolute value one, and `ω(x)` is read in `ℂ`.
- `weightedOrbitalIntegral ω δ hω ν f`, for a measure `ν` on `C_δ \ G` (with any σ-algebra),
  is `∫ q, weightedOrbitFunction ω δ hω f q ∂ν`, that is
  `∫_{C_δ \ G} ω(x) f(x⁻¹ δ x) dν(x)`. It is Mathlib's Bochner integral, equal to zero if the
  integrand is not `ν`-integrable. No normalization of `ν` is built in.

Write `F(x) = ω(x) f(x⁻¹ δ x)`. For `c ∈ C_δ` and `x ∈ G`, `F(c x) = ω(c) F(x)`. So `F` is
left `C_δ`-invariant, and descends to `C_δ \ G`, if `ω` is trivial on `C_δ`. It also descends
if `f` vanishes on the conjugacy class of `δ`, since then `F = 0`. If `ω(c) ≠ 1` for some
`c ∈ C_δ`, then `F` is left `C_δ`-invariant exactly when `f` vanishes on the conjugacy class
of `δ`. The two definitions do not use this second case: they take the proof `hω` that `ω` is
trivial on `C_δ` as an argument and are defined only with it. The statement below gives the
summand of a class on whose centralizer `ω` is not trivial the value zero.

## Setting

The statement quantifies over:

- a group `G` (universe `uG`) that is a Hausdorff, locally compact, second-countable
  topological group with its Borel σ-algebra;
- a measure `μG` on `G` that is a left Haar measure and is also right invariant, so `G` is
  unimodular;
- a subgroup `Γ` whose subspace topology is discrete, and a measure `ν` on the coset space
  `Γ \ G = LeftQuotient Γ`, with any Borel σ-algebra on it, compatible with `μG` and the
  counting measure on `Γ`: `QuotientIntegration.IsCompatible Γ μG Measure.count ν`
  (`Langlands/Analysis/Local/QuotientMeasure.lean`). Its fields say that `ν` is nonzero,
  regular and invariant under every right translation `rightTranslate Γ g`, and that for every
  continuous compactly supported `h : G → ℂ` the average `Γ g ↦ ∫ γ, h(γ g) d(count)`
  (`quotientAverage`) is `ν`-integrable with integral `∫_G h dμG`;
- a monoid homomorphism `ω : G →* Circle` that is continuous and satisfies `ω γ = 1` for every
  `γ ∈ Γ`;
- a function `ωΓ : Γ \ G → ℂ` with `ωΓ (Γ x) = ω(x)` for every `x ∈ G`. Since `ω` is trivial
  on `Γ`, there is exactly one such function. It is supplied with its defining property;
- a continuous linear operator `M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν` such that, for every `φ`, `M φ`
  is represented `ν`-almost everywhere by `q ↦ ωΓ(q) φ(q)`. So `M` is the operator `M_ω` of
  multiplication by `ω` on `L²(Γ \ G, ν)`, supplied with its defining property. Since `|ω| = 1`
  such an operator exists and is unitary;
- a homomorphism `π : G →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)` with isometric values and the
  measurability needed by `Langlands.Analysis.integratedIsometricAction`, such that `π g φ` is
  represented `ν`-almost everywhere by `q ↦ φ(q g)` (`rightTranslate Γ g`). So `π` is the right
  regular representation, supplied with its defining property as in
  `AbstractSimpleTwistedTraceFormulaStatement`;
- a continuous compactly supported function `f : C_c(G, ℂ)`.

Write `R(f) = integratedIsometricAction μG π … f …`, the operator
`φ ↦ ∫_G f(g) π(g) φ dμG(g)`.

## Hypotheses

1. `R(f) ∘ M` is trace class (`Langlands.Analysis.OperatorIdeals.IsTraceClass`).
2. The support condition: there is a compact set `C ⊆ G` such that every `x ∈ G` with
   `f(x⁻¹ γ x) ≠ 0` for some `γ ∈ Γ` is `g y` with `g ∈ Γ` and `y ∈ C`,

   `∃ C : Set G, IsCompact C ∧ ∀ x : G, ∀ γ ∈ Γ, f (x⁻¹ * γ * x) ≠ 0 → ∃ g ∈ Γ, ∃ y ∈ C, x = g * y`.

   This is hypothesis 2 of `AbstractSimpleTwistedTraceFormulaStatement` for the identity
   automorphism.
3. A natural number `n` and representatives `r : Fin n → Γ` are given. They are pairwise not
   `Γ`-conjugate: `IsTwistedConjugate Γ (MonoidHom.id G) (r i) (r j)` implies `i = j`. For the
   identity homomorphism, `IsTwistedConjugate Γ (MonoidHom.id G) δ δ'` says that
   `δ' = h⁻¹ δ h` for some `h ∈ Γ`, ordinary `Γ`-conjugacy.
4. They cover every relevant class: if `γ ∈ Γ` and `f(x⁻¹ γ x) ≠ 0` for some `x ∈ G`, then `γ`
   is `Γ`-conjugate to some `r i`. Extra representatives whose classes miss `{f ≠ 0}` are
   allowed; they contribute zero.
5. For each `i`, write `C_i = twistedCentralizer (MonoidHom.id G) (r i)`, the centralizer of
   `r_i` in `G`, and `Γ_i = Γ ∩ C_i` (as `Γ.subgroupOf C_i`). The data are:
   - a measure `μC i` on `C_i` that is right invariant, finite on compact sets and positive on
     nonempty open sets;
   - a measure `νC i` on `C_i \ G` compatible with `μG` and `μC i`
     (`IsCompatible C_i μG (μC i) (νC i)`);
   - a measure `νΓC i` on `Γ_i \ C_i` compatible with `μC i` and the counting measure on `Γ_i`
     (`IsCompatible (Γ.subgroupOf C_i) (μC i) Measure.count (νΓC i)`).
   The quotients carry Borel σ-algebras. These measures are hypotheses, not constructions: the
   statement does not assert that they exist.
6. Each `Γ_i \ C_i` has finite volume: `νΓC i univ ≠ ⊤`.
7. Each orbital integral of `f` converges absolutely: the function `C_i x ↦ f(x⁻¹ r_i x)` on
   `C_i \ G` (`twistedOrbitFunction (MonoidHom.id G) (r i) f`) is `νC i`-integrable. The
   hypothesis is on the unweighted function. Since `|ω(x)| = 1`, the weighted orbit function
   is then `νC i`-integrable whenever `ω` is trivial on `C_i`.

No hypothesis ties `ω` to `f` or to the representatives.

## Conclusion

```
operatorTrace (R(f) ∘ M) =
  ∑ i, if hω : ∀ c ∈ C_i, ω c = 1 then
      ((νΓC i univ).toReal : ℂ) * weightedOrbitalIntegral ω (r i) hω (νC i) f
    else 0
```

that is,

`tr(R(f) ∘ M_ω) = Σ_{i : ω|C_i = 1} vol(Γ_i \ C_i) · ∫_{C_i \ G} ω(x) f(x⁻¹ r_i x) d(νC i)(x)`.

A class whose centralizer carries a nontrivial value of `ω` contributes zero, whatever its
orbital integral. The condition `ω|C_i = 1` is a proposition about `C_i` and `ω`, decided by
classical logic. Here `operatorTrace` is the Library's trace
(`Langlands/Analysis/OperatorTrace.lean`). On trace-class operators it is the absolutely
convergent diagonal sum in every Hilbert basis (`operatorTraceBasis`).

The volumes and orbital integrals are taken for the supplied measures. As in
`AbstractSimpleTwistedTraceFormulaStatement`, the formula is unchanged if `μC i` is scaled by
`c > 0` and `νC i`, `νΓC i` are scaled by `c⁻¹` and `c`.

For `ω = 1` the operator `M` is the identity and every class satisfies `ω|C_i = 1`. The
conclusion is then mathematically the case `θ = id` of
`AbstractSimpleTwistedTraceFormulaStatement`, where `I_θ` is the identity and
`weightedOrbitalIntegral 1 (r i) _ (νC i) f` is the orbital integral
`∫_{C_i \ G} f(x⁻¹ r_i x) d(νC i)`. The module does not derive one statement from the other.

## Source and provenance

- Getz–Hahn, *An introduction to automorphic representations* (2024), registered
  `getz-hahn-2024-automorphic-representations`, §18.2. In the PDF,
  page = printed + 7 on the pages of §18.2 cited here, and Lemma 17.8.5 is on PDF p. 474. For a subgroup `H ≤ G × G` acting on `G` by `γ ↦ h₁⁻¹ γ h₂` and a
  quasi-character `χ` of `A_{G,H} \ H(A_F)` trivial on `H(F)`, (18.8) (printed p. 477) defines
  the relative trace `∫_{A_{G,H} H(F) \ H(A_F)} K_{π(f)}(h₁, h₂) χ⁻¹(h₁, h₂) d(h₁, h₂)`.
  A class `γ` is called relevant if `χ|_{H_γ(A_F)} = 1`, where `H_γ` is the stabilizer of `γ`
  in `H`, and for relevant `γ` (18.11) (printed pp. 477–478) defines the relative orbital
  integral `RO_γ(f) = ∫ f(h₁⁻¹ γ h₂) χ⁻¹(h₁, h₂)` over `(A \ H_γ(A_F)) \ (A_{G,H} \ H(A_F))`.
  Theorem 18.2.5 (printed p. 479) is the simple relative trace formula
  `Σ_π rtr_π(f) = Σ_{[γ]} τ(H_γ) RO_γ(f)`, the sum on the right over relevant classes. Its
  proof (printed p. 481) unfolds the integral (18.19) of `K_f(h₁, h₂) χ⁻¹(h₁, h₂)` into a sum
  over classes of the integral in `RO_γ(f)` times the inner integral
  `∫_{A H_γ(F) \ H_γ(A_F)} χ⁻¹(h_γ) dh_γ`, and evaluates the inner integral by Lemma 17.8.5
  (printed p. 466, PDF p. 474): it is `τ(H_γ)` if `χ|_{H_γ(A_F)}` is trivial and `0` otherwise. This gives
  (18.20).

  The present statement is the case in which `H` is the diagonal copy of `G` and
  `χ(g, g) = ω(g)⁻¹`. Then `H_γ` is the centralizer of `γ`, a class is relevant exactly when
  `ω` is trivial on the centralizer, the integral (18.19) is `∫ K_f(g, g) ω(g) dg` over the
  diagonal copy of `[G]`, and `RO_γ(f)` is the weighted orbital integral
  `∫ f(g⁻¹ γ g) ω(g) dg`. The vanishing of the non-relevant classes in the conclusion is
  Lemma 17.8.5.
- Henniart–Herb, *Automorphic induction for GL(n) (over local non-Archimedean fields)*, Duke
  Math. J. 78 (1995), registered `henniart-herb-1995-induction`, §7.1 (printed pp. 161–162)
  and Lemma 7.3 with its proof (printed pp. 163–165, PDF pp. 33–35). For a cyclic extension
  `E/F` of global fields of degree `d` and a character `κ` of order `d` of the idele class
  group of `F` trivial on the norms from `E`, they extend `κ` to `G(A_F) = GL(n, A_F)` by
  `κ(g) = κ(det g)` and let `I_κ` be multiplication by `κ` on
  `L²(G(F) Z(A_F) \ G(A_F), χ')`. The twisted orbital integral is
  `Λ^κ(φ_v, γ) = ∫_{G_γ(F_v) \ G_v} φ_v(g⁻¹ γ g) κ_v(g) dg` when `κ_v` is trivial on
  `G_γ(F_v)`, and `0` otherwise (printed p. 164). Lemma 7.3 is
  `trace(R_cusp(φ) I_κ) = Σ_γ vol(G_γ(F) Z(A_F) \ G_γ(A_F)) Λ^κ(φ, γ)` for test functions
  with a supercuspidal component and a regular elliptic support condition, the sum running over
  the regular elliptic conjugacy classes of `G(F)` represented by elements of
  `H(E) = GL(m, E)`, `n = md`. The proof
  (printed pp. 164–165) is the argument outlined below: the kernel of `R(φ) I_κ` is
  `K(x, y) κ(y)`; the trace is `∫ Σ_γ φ(g⁻¹ γ g) κ(g) dg`; the compact support of
  `Σ_γ |φ(g⁻¹ γ g)|` modulo `G(F) Z(A_F)` allows the exchange of sum and integral; and the
  integral of `κ` over `G_γ(F) Z(A_F) \ G_γ(A_F)` is zero unless `κ` is trivial on
  `G_γ(A_F)` (printed p. 165).
- Deligne–Kazhdan–Vignéras 1984, Appendix A.1 (registered
  `bdkv-1984-representations-local-field`, printed pp. 41–44), for the unweighted simple
  trace formula with a central character, as described on the page of
  `AbstractSimpleTwistedTraceFormulaStatement`.

No source prints this abstract statement. It is derived content: the geometric half of the
argument of Getz–Hahn Theorem 18.2.5 for the diagonal subgroup and a character, which is
also the argument of Henniart–Herb Lemma 7.3, abstracted from `A_G \ G(A_F)` and `G(F)` to a
unimodular group `G` and a discrete subgroup `Γ`. The source hypotheses are replaced by
explicit hypotheses in the same way as in `AbstractSimpleTwistedTraceFormulaStatement`:

- trace class of `R(f) ∘ M_ω` is hypothesis 1. In the sources `R(f)` has cuspidal image
  (Getz–Hahn) or sends `L²` automorphic forms to cusp forms (Henniart–Herb), and `M_ω` is
  unitary;
- the compact support of `x ↦ Σ_γ |f(x⁻¹ γ x)|` modulo `Γ` is hypothesis 2. Henniart–Herb
  derive it from their support conditions and use it to exchange sum and integral (printed
  p. 164). Getz–Hahn justify the unfolding differently, by the absolute convergence bound
  (18.21): each relative orbital integral converges absolutely by their Proposition 18.2.4, and
  only finitely many classes contribute (Theorem 17.7.10 and Lemma 18.2.6; printed
  pp. 481–482);
- the finiteness of the contributing classes, the finiteness of their volumes and the
  absolute convergence of their orbital integrals, which the sources derive from ellipticity
  (Getz–Hahn printed pp. 481–482; Henniart–Herb printed p. 164), are hypotheses 3–4, 6 and 7;
- the measures are supplied and tied together by `IsCompatible` (hypothesis 5).

There is no central character here. In Henniart–Herb `κ` is trivial on the centre `Z(A_F)`
(for a scalar `z`, `κ(det z) = κ(z)ⁿ = 1`, since `κ` has order `d` and
`d` divides `n = md`), so `I_κ` acts on
functions with a fixed central character; transporting the present statement to that
setting is a separate comparison and is not claimed here.

The following outline of a proof is explanation only; the module proves nothing, and the
outline is not part of the statement. Since `ω` is trivial on `Γ`, the operator `R(f) ∘ M_ω`
has kernel `K(x, y) ω(y)` on `Γ \ G`, where `K(x, y) = Σ_{γ ∈ Γ} f(x⁻¹ γ y)` is the kernel of
`R(f)` (`twistedKernel Γ (MonoidHom.id G) f` in `Langlands.TraceFormula.TwistedOrbital`).
Its trace is the integral of the kernel along the diagonal, `∫_{Γ \ G} K(x, x) ω(x) dν`, by
Brislawn's Corollary 3.2, which the Library states as
`Langlands.Analysis.OperatorIdeals.TraceClassContinuousKernelDiagonalStatement` (module
`Langlands.Analysis.TraceClassKernelDiagonalStatement`; not imported here). Grouping the `γ`
by `Γ`-conjugacy class and using hypothesis 2 to exchange sum and integral, as in the outline
on the page of `AbstractSimpleTwistedTraceFormulaStatement`, the class of `r_i` contributes
`∫_{Γ_i \ G} ω(x) f(x⁻¹ r_i x)`. Integration in stages over `Γ_i \ C_i` and `C_i \ G` writes
this as the integral over `C_i x ∈ C_i \ G` of the average of the full integrand on the fibre,

`A(x) = ∫_{Γ_i \ C_i} ω(c x) f((c x)⁻¹ r_i (c x)) d(νΓC i)(c)`.

The function `c ↦ ω(c x)` is defined on `Γ_i \ C_i` because `ω` is trivial on `Γ`. The average
`A` is a function on `C_i \ G` in every case: replacing `x` by `c₀ x` with `c₀ ∈ C_i`
right-translates the fibre variable `c` by `c₀`, and `νΓC i` is right invariant, so
`A(c₀ x) = A(x)`. Since `c` commutes with `r_i`,
`A(x) = ω(x) f(x⁻¹ r_i x) ∫_{Γ_i \ C_i} ω(c) dc`. If `ω` is trivial on `C_i`, the last integral
is `vol(Γ_i \ C_i)`, and `A` is `vol(Γ_i \ C_i)` times the weighted orbit function. Otherwise
choose `c₀ ∈ C_i` with `ω(c₀) ≠ 1`; the right invariance of `νΓC i` and the finiteness of the
volume give `∫ ω(c c₀) dc = ∫ ω(c) dc`, so `(ω(c₀) − 1) ∫ ω(c) dc = 0`, the last integral is
zero and `A = 0`. This is Getz–Hahn's Lemma 17.8.5 in the abstract setting.
