import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # The proper Levi remainder of the `t`-discrete term

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1206, with the weights of Labesse–Waldspurger, *La formule des traces tordue d'après
le Friday Morning Seminar*, section *Développement spectral fin*, proposition
`spectrediscret`.

The `t`-discrete term is a sum over the `G(F)`-conjugacy classes of rational Levi subgroups
`M` and the regular rational twisted normalizers `u` of `M` modulo `M(F)` of

`w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹ tr(M_{P|u.P}(0) ρ_{P,disc}(u, f, ω))`,

restricted to the selected part. This module defines the rational data of a class (`LeviDatum`),
the order `w(M) = [Norm_{G(F)}(M(F)) : M(F)]` (`weylOrder`), the twisted normalizer classes
(`TwistedClass`) and their regular ones (`RegularClass`), the coefficients, the Hilbert-space
data of the proper terms (`ProperTerms`) and the remainder `R` (`ProperTerms.remainder`), the
sum over the proper classes. It shows that the class `M = G` has a single regular class, of
coefficient `1`, so that the full expansion is the trace of the selected compression plus `R`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Endoscopy.RationalPullback Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.L2Factorization MeasureTheory

universe uG uH uK uI

section Rational

variable {G : Type uG} [Group G]

/-- `w(M) = [Norm_{G(F)}(M(F)) : M(F)]`, the order of the normalizer quotient. -/
def weylOrder (GF MF : Subgroup G) : ℕ :=
  MF.relIndex (Subgroup.normalizer (MF : Set G) ⊓ GF)

/-- `w(G) = 1`. -/
theorem weylOrder_self (GF : Subgroup G) : weylOrder GF GF = 1 := by
  rw [weylOrder, inf_of_le_right Subgroup.le_normalizer, Subgroup.relIndex_self]

/-- The rational `d` such that `u = dθ` normalizes `M(F)`. -/
def twistedNormalizer (GF MF : Subgroup G) (θ : G ≃* G) : Set G :=
  {d | d ∈ GF ∧ MF.map (adjoint θ d).toMonoidHom = MF}

/-- `u` modulo `M(F)` on the left: `dθ ∼ eθ` when `e d⁻¹ ∈ M(F)`. -/
def twistedNormalizerSetoid (GF MF : Subgroup G) (θ : G ≃* G) :
    Setoid (twistedNormalizer GF MF θ) where
  r d e := e.val * d.val⁻¹ ∈ MF
  iseqv := by
    refine ⟨fun d => by simp [MF.one_mem], fun {d e} h => ?_, fun {d e k} h₁ h₂ => ?_⟩
    · simpa using MF.inv_mem h
    · simpa [mul_assoc] using MF.mul_mem h₂ h₁

/-- The rational twisted normalizers of `M` modulo `M(F)`. -/
abbrev TwistedClass (GF MF : Subgroup G) (θ : G ≃* G) :=
  Quotient (twistedNormalizerSetoid GF MF θ)

/-- For `M = G` there is at most one class. -/
theorem twistedClass_subsingleton (GF : Subgroup G) (θ : G ≃* G) :
    Subsingleton (TwistedClass GF GF θ) :=
  ⟨fun p q => Quotient.inductionOn₂ p q fun d e =>
    Quotient.sound (GF.mul_mem e.2.1 (GF.inv_mem d.2.1))⟩

/-- For `M = G` the base point `u = θ` is a twisted normalizer when `θ` preserves `G(F)`. -/
theorem one_mem_twistedNormalizer (GF : Subgroup G) (θ : G ≃* G)
    (hθ : ∀ x, θ x ∈ GF ↔ x ∈ GF) : (1 : G) ∈ twistedNormalizer GF GF θ := by
  refine ⟨GF.one_mem, ?_⟩
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, adjoint_apply, one_mul, inv_one,
    mul_one]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hθ y).mpr hy
  · intro hx
    exact ⟨θ.symm x, (hθ _).mp (by simpa using hx), by simp⟩

end Rational

section LeviDatum

variable {G : Type uG} [Group G]

/-- **The rational data of a Levi class**: `M(F)`, the unipotent radical `U_P(𝔸)` of a fixed
`P ∈ 𝒫(M)`, coordinates `𝔞_M ≅ ℝ^dim`, the subspace `𝔞_G`, and the linear action on `𝔞_M` of
the twisted elements `u = dθ` normalizing `M`, which preserves `𝔞_G` and depends only on `u`
modulo `M(F)`. -/
structure LeviDatum (G : Type uG) [Group G] (GF : Subgroup G) (θ : G ≃* G) where
  /-- `M(F)`. -/
  MF : Subgroup G
  le_GF : MF ≤ GF
  /-- `U_P(𝔸)`. -/
  UP : Subgroup G
  /-- `dim 𝔞_M`. -/
  dim : ℕ
  /-- `𝔞_G ⊆ 𝔞_M`. -/
  aG : Submodule ℝ (Fin dim → ℝ)
  /-- The action of `u = dθ` on `𝔞_M`. -/
  act : G → (Fin dim → ℝ) →ₗ[ℝ] (Fin dim → ℝ)
  act_aG : ∀ d, aG ≤ aG.comap (act d - 1)
  act_mul : ∀ d, ∀ m ∈ MF, act (m * d) = act d

variable {GF : Subgroup G} {θ : G ≃* G}

theorem quotientDet_congr {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    {e₁ e₂ : V →ₗ[ℝ] V} (h : e₁ = e₂) (h₁ : W ≤ W.comap e₁) (h₂ : W ≤ W.comap e₂) :
    quotientDet W e₁ h₁ = quotientDet W e₂ h₂ := by
  subst h
  rfl

/-- `det(u - 1 | 𝔞_M/𝔞_G)` for `u = dθ`. -/
def LeviDatum.det (L : LeviDatum G GF θ) (d : G) : ℝ :=
  quotientDet L.aG (L.act d - 1) (L.act_aG d)

/-- The determinant on classes modulo `M(F)`. -/
def LeviDatum.classDet (L : LeviDatum G GF θ) : TwistedClass GF L.MF θ → ℝ :=
  Quotient.lift (fun d => L.det d.val) fun d e h => by
    have he : e.val = (e.val * d.val⁻¹) * d.val := by group
    show L.det d.val = L.det e.val
    simp only [LeviDatum.det]
    exact quotientDet_congr _ (by rw [he, L.act_mul _ _ h]) _ _

theorem LeviDatum.classDet_mk (L : LeviDatum G GF θ) (d : twistedNormalizer GF L.MF θ) :
    L.classDet ⟦d⟧ = L.det d.val :=
  rfl

/-- `M` is proper: `𝔞_G ≠ 𝔞_M`. -/
def LeviDatum.IsProper (L : LeviDatum G GF θ) : Prop :=
  L.aG ≠ ⊤

/-- **The regular classes**: `u` modulo `M(F)` with `det(u - 1 | 𝔞_M/𝔞_G) ≠ 0`. -/
def RegularClass (L : LeviDatum G GF θ) : Type uG :=
  {q : TwistedClass GF L.MF θ // L.classDet q ≠ 0}

/-- **The coefficient** `w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹`. -/
def LeviDatum.coefficient (L : LeviDatum G GF θ) (q : TwistedClass GF L.MF θ) : ℝ :=
  (weylOrder GF L.MF : ℝ)⁻¹ * |L.classDet q|⁻¹

/-- The representative `d` of a regular class, `u = dθ`. -/
def RegularClass.rep {L : LeviDatum G GF θ} (q : RegularClass L) : G :=
  q.val.out.val

theorem quotientDet_of_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (W : Submodule ℝ V) (hW : W = ⊤) (e : V →ₗ[ℝ] V) (he : W ≤ W.comap e) :
    quotientDet W e he = 1 := by
  subst hW
  rw [quotientDet_eq_pow ⊤ e he 0 (fun _ => Submodule.mem_top)]
  have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℝ V)
  rw [finrank_top] at h
  have h0 : Module.finrank ℝ (V ⧸ (⊤ : Submodule ℝ V)) = 0 := by omega
  rw [h0, pow_zero]

/-- **The class `M = G`**: when `M(F) = G(F)` and `𝔞_G = 𝔞_M`, every class has
coefficient `1`. -/
theorem LeviDatum.coefficient_of_top (L : LeviDatum G GF θ) (hMF : L.MF = GF)
    (htop : L.aG = ⊤) (q : TwistedClass GF L.MF θ) : L.coefficient q = 1 := by
  have hdet : L.classDet q = 1 := by
    induction q using Quotient.inductionOn with
    | h d => exact quotientDet_of_eq_top _ htop _ _
  rw [LeviDatum.coefficient, hdet, hMF, weylOrder_self]
  norm_num

/-- **The class `M = G` has exactly one regular class**, `u = θ`. -/
theorem LeviDatum.regularClass_top (L : LeviDatum G GF θ) (hMF : L.MF = GF) (htop : L.aG = ⊤)
    (hθ : ∀ x, θ x ∈ GF ↔ x ∈ GF) :
    Nonempty (RegularClass L) ∧ Subsingleton (RegularClass L) := by
  have hsub : Subsingleton (TwistedClass GF L.MF θ) := by
    rw [hMF]
    exact twistedClass_subsingleton GF θ
  refine ⟨?_, ⟨fun p q => Subtype.ext (Subsingleton.elim _ _)⟩⟩
  have h1 : (1 : G) ∈ twistedNormalizer GF L.MF θ := by
    rw [hMF]
    exact one_mem_twistedNormalizer GF θ hθ
  refine ⟨⟨⟦⟨1, h1⟩⟧, ?_⟩⟩
  rw [LeviDatum.classDet_mk, LeviDatum.det, quotientDet_of_eq_top _ htop]
  exact one_ne_zero

end LeviDatum

/-- The closed span of a set of isotypic parts. -/
def selectedSpan {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} (S : Set (isotypicParts ρ hρ)) : Submodule ℂ H :=
  (⨆ E : S, (E.1 : Submodule ℂ H)).topologicalClosure

/-- The selected span is closed, hence complete. -/
instance selectedSpan.completeSpace {G : Type uG} [Group G] {H : Type uH}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} (S : Set (isotypicParts ρ hρ)) :
    CompleteSpace (selectedSpan S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

section Terms

variable {G : Type uG} [Group G] [MeasurableSpace G]

/-- **The Hilbert-space data of the proper terms** at the adelic point `γ = aθ`. For each proper
Levi class `l` (with rational data `levi l`): the completed discrete automorphic forms `HP l` on
`M(F)U_P(𝔸)\G(𝔸)` with the right regular representation and its realization, the selected
isotypic parts; for each regular class `i = (l, u)`: the space `HQ i` on
`M(F)U_{u.P}(𝔸)\G(𝔸)` and its realization, a unitary `transferOp i` realizing `γ_ω`, and the
unitary intertwiner `intertwiningOp i = M_{P|u.P}(0)`. -/
structure ProperTerms (μ : Measure G) (θ : G ≃* G) (ω : G →* Circle) (a : G) (GF : Subgroup G)
    {κ : Type uK} (levi : κ → LeviDatum G GF θ)
    (HP : κ → Type uH) [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    (HQ : (Σ l, RegularClass (levi l)) → Type uH) [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)] where
  proper : ∀ l, (levi l).IsProper
  ρP : ∀ l, Representation ℂ G (HP l)
  norm_ρP : ∀ l g x, ‖ρP l g x‖ = ‖x‖
  measurable : ∀ l x, AEStronglyMeasurable (fun g => boundedAction (ρP l) (norm_ρP l) g x) μ
  trivial_ω : ∀ l, ∀ x ∈ (levi l).MF ⊔ (levi l).UP, ω x = 1
  RP : ∀ l, Realization (ρP l) ((levi l).MF ⊔ (levi l).UP)
  selected : ∀ l, Set (isotypicParts (ρP l) (norm_ρP l))
  ρQ : ∀ i, Representation ℂ G (HQ i)
  norm_ρQ : ∀ i g x, ‖ρQ i g x‖ = ‖x‖
  RQ : ∀ i : Σ l, RegularClass (levi l),
    Realization (ρQ i) (((levi i.1).MF ⊔ (levi i.1).UP).map (adjoint θ i.2.rep).toMonoidHom)
  transferOp : ∀ i : Σ l, RegularClass (levi l), HP i.1 ≃ₗᵢ[ℂ] HQ i
  realizes : ∀ i : Σ l, RegularClass (levi l),
    RealizesTransfer θ ω _ (trivial_ω i.1) i.2.rep a (RP i.1) (RQ i) (transferOp i)
  intertwiningOp : ∀ i : Σ l, RegularClass (levi l), HQ i ≃ₗᵢ[ℂ] HP i.1
  intertwines : ∀ i, IsIntertwiner (ρQ i) (ρP i.1) (intertwiningOp i)

namespace ProperTerms

variable {μ : Measure G} {θ : G ≃* G} {ω : G →* Circle} {a : G} {GF : Subgroup G}
  {κ : Type uK} {levi : κ → LeviDatum G GF θ}
  {HP : κ → Type uH} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type uH} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms μ θ ω a GF levi HP HQ)

/-- **The operator `M_{P|u.P}(0) ∘ γ_ω`** of the regular class `i = (M, u)`. -/
def twistOp (i : Σ l, RegularClass (levi l)) : HP i.1 ≃ₗᵢ[ℂ] HP i.1 :=
  (P.transferOp i).trans (P.intertwiningOp i)

/-- The operator of each regular class is twisted covariant for `Ad(γ)`. -/
theorem twistCovariant_twistOp (i : Σ l, RegularClass (levi l)) :
    TwistCovariant (P.ρP i.1) (adjoint θ a) ω (P.twistOp i) :=
  twistCovariant_trans
    (isTwistedTransfer_of_realizes θ ω _ (P.trivial_ω i.1) i.2.rep a (P.norm_ρP i.1)
      (P.norm_ρQ i) (P.RP i.1) (P.RQ i) (P.transferOp i) (P.realizes i))
    (P.intertwines i)

variable {ι : Type uI} (test : ι → G → ℂ) (htest : ∀ f, Integrable (test f) μ)

/-- The test operator `ρ_P(f⁰)` of the normalized test on the space of `l`. -/
def testOp (l : κ) (f : ι) : HP l →L[ℂ] HP l :=
  testOperator μ (P.ρP l) (P.norm_ρP l) (P.measurable l) (test f) (htest f)

/-- The selected compression of `ρ_P(f⁰) ∘ M_{P|u.P}(0) ∘ γ_ω`. -/
def compression (i : Σ l, RegularClass (levi l)) (f : ι) :
    selectedSpan (P.selected i.1) →L[ℂ] selectedSpan (P.selected i.1) :=
  summandCompression (selectedSpan (P.selected i.1))
    (P.testOp test htest i.1 f ∘L (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)

/-- **The trace-class input of the proper terms**: each selected compression is trace class. -/
def TraceClassInput : Prop :=
  ∀ i f, IsTraceClass (P.compression test htest i f)

/-- A finite-dimensional selected span gives the trace-class input (for instance when the
selected part has finitely many isotypic parts, each of finite multiplicity and finite
dimension, as in Harish-Chandra's finiteness theorem for automorphic forms of fixed `K`-type
and infinitesimal character). -/
theorem traceClassInput_of_finiteDimensional
    (h : ∀ l, FiniteDimensional ℂ (selectedSpan (P.selected l))) :
    P.TraceClassInput test htest := by
  intro i f
  have := h i.1
  exact isTraceClass_of_finiteDimensional _

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- **The proper Levi remainder**
`R(f) = ∑_{M proper} ∑_{u regular} w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹
  tr(selected compression of ρ_P(f⁰) M_{P|u.P}(0) γ_ω)`. -/
def remainder (f : ι) : ℂ :=
  ∑ i : Σ l, RegularClass (levi l),
    ((levi i.1).coefficient i.2.val : ℂ) * operatorTrace (P.compression test htest i f)

end ProperTerms

end Terms

section Expansion

variable {G : Type uG} [Group G] [MeasurableSpace G] {μ : Measure G} {θ : G ≃* G}
  {ω : G →* Circle} {a : G} {GF : Subgroup G}
  {κ : Type uK} {levi : κ → LeviDatum G GF θ}
  {HP : κ → Type uH} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type uH} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type uI}

/-- **The `t`-discrete expansion**: the terms of the class `M = G` (rational data `LG`, space
`H`, representation `ρ`, twisted operator `U = ρ_disc(γ, ω)`, selected parts `S`) plus the
proper terms. -/
def expansion (LG : LeviDatum G GF θ) [Fintype (RegularClass LG)] (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ)
    (U : H ≃ₗᵢ[ℂ] H) (S : Set (isotypicParts ρ hρ)) (test : ι → G → ℂ)
    (htest : ∀ f, Integrable (test f) μ) (P : ProperTerms μ θ ω a GF levi HP HQ) (f : ι) : ℂ :=
  (∑ q : RegularClass LG, (LG.coefficient q.val : ℂ) *
    operatorTrace (summandCompression (selectedSpan S)
      (testOperator μ ρ hρ hmeas (test f) (htest f) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap))) +
    P.remainder test htest f

/-- **Separation of the discrete term**: the class `M = G` contributes exactly the trace of the
selected compression of `ρ(f⁰) U`, and the proper classes contribute `R`. The only analytic
input is the trace-class property of the selected compression of the class `M = G`. -/
theorem discreteTermSeparation_expansion (LG : LeviDatum G GF θ) [Fintype (RegularClass LG)]
    (hMF : LG.MF = GF) (htop : LG.aG = ⊤) (hθ : ∀ x, θ x ∈ GF ↔ x ∈ GF)
    (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ)
    (U : H ≃ₗᵢ[ℂ] H) (S : Set (isotypicParts ρ hρ)) (test : ι → G → ℂ)
    (htest : ∀ f, Integrable (test f) μ) (P : ProperTerms μ θ ω a GF levi HP HQ)
    (htrace : ∀ f, IsTraceClass (summandCompression (selectedSpan S)
      (testOperator μ ρ hρ hmeas (test f) (htest f) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap))) :
    DiscreteTermSeparation (expansion LG ρ hρ hmeas U S test htest P) (P.remainder test htest)
      (fun f => testOperator μ ρ hρ hmeas (test f) (htest f)) U S := by
  intro f
  refine ⟨htrace f, ?_⟩
  obtain ⟨⟨q₀⟩, hsub⟩ := LG.regularClass_top hMF htop hθ
  rw [expansion, Fintype.sum_subsingleton _ q₀, LG.coefficient_of_top hMF htop]
  simp only [Complex.ofReal_one, one_mul]
  rfl

end Expansion

section Independence

variable {G : Type uG} [Group G] [MeasurableSpace G]
  {H H' HQ HQ' : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ] [NormedAddCommGroup HQ']
  [InnerProductSpace ℂ HQ']

/-- **Independence of the parabolic subgroup and of the representative of the class.** Let
`A = M_{P'|P}(0) : H_P ≃ H_{P'}` and `B = M_{u.P'|u.P}(0) : H_{u.P} ≃ H_{u.P'}` be unitary,
with `A` intertwining, `T' A = B T` (transport of `γ_ω`) and `M' B = A M` (cocycle relation),
and let the selected span for `P'` be the image `A(S)`. Then the selected compression of
`ρ_{P'}(f⁰) M' T'` is trace class when that of `ρ_P(f⁰) M T` is, with the same trace. -/
theorem weightedTrace_independent (μ : Measure G) (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ)
    (ρ' : Representation ℂ G H') (hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖)
    (hmeas' : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ' hρ' g x) μ)
    (T : H ≃ₗᵢ[ℂ] HQ) (M : HQ ≃ₗᵢ[ℂ] H) (T' : H' ≃ₗᵢ[ℂ] HQ') (M' : HQ' ≃ₗᵢ[ℂ] H')
    (A : H ≃ₗᵢ[ℂ] H') (hA : ∀ g x, A (ρ g x) = ρ' g (A x)) (B : HQ ≃ₗᵢ[ℂ] HQ')
    (htransport : ∀ x, T' (A x) = B (T x)) (hcocycle : ∀ y, M' (B y) = A (M y))
    (S : Submodule ℂ H) [CompleteSpace S] [CompleteSpace (S.map (A.toLinearEquiv : H →ₗ[ℂ] H'))]
    (f : G → ℂ) (hf : Integrable f μ)
    (htr : IsTraceClass (summandCompression S (testOperator μ ρ hρ hmeas f hf ∘L
      (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap))) :
    IsTraceClass (summandCompression (S.map (A.toLinearEquiv : H →ₗ[ℂ] H'))
      (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) ∧
    operatorTrace (summandCompression (S.map (A.toLinearEquiv : H →ₗ[ℂ] H'))
      (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) =
    operatorTrace (summandCompression S (testOperator μ ρ hρ hmeas f hf ∘L
      (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap)) := by
  refine trace_summandCompression_conj A S _ _ (fun x => ?_) htr
  change testOperator μ ρ' hρ' hmeas' f hf ((T'.trans M') (A x)) =
    A (testOperator μ ρ hρ hmeas f hf ((T.trans M) x))
  rw [trans_conj T M T' M' A B htransport hcocycle,
    testOperator_intertwine μ ρ hρ hmeas ρ' hρ' hmeas' A hA f hf]

end Independence

section Central

variable {G : Type uG} [Group G]
  {HP HQ : Type uH} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
  [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ]
  {ρP : Representation ℂ G HP} {ρQ : Representation ℂ G HQ}

/-- **The central transformation law of the realized forms**: if a form `x` on
`M(F)U_P(𝔸)\G(𝔸)` satisfies `φ(zg) = χ(z) φ(g)` for `z ∈ A`, its image under a realized
`γ_ω` satisfies `φ'(Ad(u)(z) g) = χ(z) ω(z) φ'(g)`. -/
theorem realizes_central (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G)
    (hω : ∀ x ∈ Γ, ω x = 1) (d a : G) (RP : Realization ρP Γ)
    (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom)) (T : HP ≃ₗᵢ[ℂ] HQ)
    (h : RealizesTransfer θ ω Γ hω d a RP RQ T) (A : Subgroup G) (χ : A →* Circle) :
    ∃ hT : ∀ x ∈ RP.forms, T x ∈ RQ.forms, ∀ x : RP.forms, TransformsBy Γ A χ (RP.eval x) →
      ∀ (z : A) (g : G), (RQ.eval ⟨T x, hT x x.2⟩).val (adjoint θ d z.val * g) =
        ((χ z * ω z.val : Circle) : ℂ) * (RQ.eval ⟨T x, hT x x.2⟩).val g := by
  obtain ⟨hT, hev⟩ := h
  refine ⟨hT, fun x hx z g => ?_⟩
  rw [hev x]
  exact transfer_central θ ω Γ hω d a A χ (RP.eval x) hx z g

end Central

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
