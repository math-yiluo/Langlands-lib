import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder

/-! # The twisted normalizer classes form a torsor under the rational Weyl group

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1206, and X.2: the terms of the `t`-discrete part attached to a rational Levi subgroup
`M` are indexed by the rational twisted normalizers `u = dθ` of `M` modulo `M(F)`. This module
shows that these classes `W^{G̃}(M)` form a torsor under
`W(M) = Norm_{G(F)}(M(F))/M(F)` (`WeylGroup`), acting by left multiplication, so that there
are exactly `w(M)` of them whenever there is one (`nat_card_twistedClass`). It also shows that
`u` modulo `M(F)` on the left is `u` modulo `M(F)` on the right (`mk_mul_apply`), and that
conjugation `u ↦ n u n⁻¹` by `n ∈ Norm_{G(F)}(M(F))` preserves the classes, their
determinant `det(u - 1 | 𝔞_M/𝔞_G)`, their regularity and their coefficient, as soon as the action
of `u` on `𝔞_M` is compatible with that of `Norm_{G(F)}(M(F))` (`LeviDatum.WeylCompatible`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe uG

section Torsor

variable {G : Type uG} [Group G]

/-- `f(H) = H` for an automorphism `f` exactly when `x ∈ H ↔ f x ∈ H` for every `x`. -/
theorem map_eq_self_iff (f : G ≃* G) (H : Subgroup G) :
    H.map f.toMonoidHom = H ↔ ∀ x, x ∈ H ↔ f x ∈ H := by
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← f.injective hyx]
  · intro h
    ext y
    refine ⟨?_, fun hy => ⟨f.symm y, (h _).2 (by simpa using hy), by simp⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (h x).1 hx

/-- `d ∈ G(F)` is a twisted normalizer of `M(F)` when `x ∈ M(F) ↔ d θ(x) d⁻¹ ∈ M(F)`. -/
theorem mem_twistedNormalizer_iff {GF MF : Subgroup G} {θ : G ≃* G} {d : G} :
    d ∈ twistedNormalizer GF MF θ ↔ d ∈ GF ∧ ∀ x, x ∈ MF ↔ d * θ x * d⁻¹ ∈ MF := by
  rw [twistedNormalizer, Set.mem_ofPred_eq, map_eq_self_iff]
  simp only [adjoint_apply]

/-- `Norm_{G(F)}(M(F))`. -/
def rationalNormalizer (GF MF : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (MF : Set G) ⊓ GF

theorem mem_rationalNormalizer_iff {GF MF : Subgroup G} {n : G} :
    n ∈ rationalNormalizer GF MF ↔ (∀ x, x ∈ MF ↔ n * x * n⁻¹ ∈ MF) ∧ n ∈ GF := by
  rw [rationalNormalizer, Subgroup.mem_inf, Subgroup.mem_normalizer_iff]

instance normal_subgroupOf_rationalNormalizer (GF MF : Subgroup G) :
    (MF.subgroupOf (rationalNormalizer GF MF)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact ((mem_rationalNormalizer_iff.mp g.2).1 n.val).1 hn

/-- **The rational Weyl group** `W(M) = Norm_{G(F)}(M(F))/M(F)`. -/
abbrev WeylGroup (GF MF : Subgroup G) :=
  rationalNormalizer GF MF ⧸ MF.subgroupOf (rationalNormalizer GF MF)

/-- `|W(M)| = w(M)`. -/
theorem nat_card_weylGroup (GF MF : Subgroup G) : Nat.card (WeylGroup GF MF) = weylOrder GF MF :=
  rfl

variable {GF MF : Subgroup G} {θ : G ≃* G}

/-- `Norm_{G(F)}(M(F))` multiplies twisted normalizers on the left: `u ↦ n u`. -/
theorem mul_mem_twistedNormalizer {n d : G} (hn : n ∈ rationalNormalizer GF MF)
    (hd : d ∈ twistedNormalizer GF MF θ) : n * d ∈ twistedNormalizer GF MF θ := by
  rw [mem_twistedNormalizer_iff] at hd ⊢
  obtain ⟨hnN, hnGF⟩ := mem_rationalNormalizer_iff.mp hn
  refine ⟨GF.mul_mem hnGF hd.1, fun x => ?_⟩
  rw [hd.2 x, hnN (d * θ x * d⁻¹),
    show n * d * θ x * (n * d)⁻¹ = n * (d * θ x * d⁻¹) * n⁻¹ by group]

/-- Two twisted normalizers differ by an element of `Norm_{G(F)}(M(F))`. -/
theorem mul_inv_mem_rationalNormalizer {d e : G} (hd : d ∈ twistedNormalizer GF MF θ)
    (he : e ∈ twistedNormalizer GF MF θ) : e * d⁻¹ ∈ rationalNormalizer GF MF := by
  rw [mem_twistedNormalizer_iff] at hd he
  refine mem_rationalNormalizer_iff.mpr ⟨fun h => ?_, GF.mul_mem he.1 (GF.inv_mem hd.1)⟩
  obtain ⟨x, rfl⟩ : ∃ x, h = d * θ x * d⁻¹ :=
    ⟨θ.symm (d⁻¹ * h * d), by rw [MulEquiv.apply_symm_apply]; group⟩
  rw [← hd.2 x, he.2 x, show e * d⁻¹ * (d * θ x * d⁻¹) * (e * d⁻¹)⁻¹ = e * θ x * e⁻¹ by group]

/-- Left multiplication of the twisted normalizers by `Norm_{G(F)}(M(F))`. -/
instance : MulAction (rationalNormalizer GF MF) (twistedNormalizer GF MF θ) where
  smul n d := ⟨n.val * d.val, mul_mem_twistedNormalizer n.2 d.2⟩
  one_smul d := Subtype.ext (one_mul d.val)
  mul_smul n n' d := Subtype.ext (mul_assoc n.val n'.val d.val)

theorem coe_smul (n : rationalNormalizer GF MF) (d : twistedNormalizer GF MF θ) :
    (n • d).val = n.val * d.val :=
  rfl

theorem smul_rel (n : rationalNormalizer GF MF) {d e : twistedNormalizer GF MF θ}
    (h : (twistedNormalizerSetoid GF MF θ).r d e) :
    (twistedNormalizerSetoid GF MF θ).r (n • d) (n • e) := by
  change e.val * d.val⁻¹ ∈ MF at h
  change n.val * e.val * (n.val * d.val)⁻¹ ∈ MF
  rw [show n.val * e.val * (n.val * d.val)⁻¹ = n.val * (e.val * d.val⁻¹) * n.val⁻¹ by group]
  exact ((mem_rationalNormalizer_iff.mp n.2).1 _).1 h

/-- Left multiplication of the classes by `Norm_{G(F)}(M(F))`: `n · [u] = [n u]`. -/
instance : MulAction (rationalNormalizer GF MF) (TwistedClass GF MF θ) where
  smul n := Quotient.map' (n • ·) fun _ _ h => smul_rel n h
  one_smul q := Quotient.inductionOn q fun d => congrArg (Quotient.mk _) (one_smul _ d)
  mul_smul n n' q := Quotient.inductionOn q fun d => congrArg (Quotient.mk _) (mul_smul n n' d)

theorem smul_mk (n : rationalNormalizer GF MF) (d : twistedNormalizer GF MF θ) :
    n • (⟦d⟧ : TwistedClass GF MF θ) = ⟦n • d⟧ :=
  rfl

/-- `M(F)` acts trivially on the classes. -/
theorem smul_eq_of_mem (n : rationalNormalizer GF MF) (hn : n.val ∈ MF)
    (q : TwistedClass GF MF θ) : n • q = q := by
  induction q using Quotient.inductionOn with
  | h d =>
    rw [smul_mk]
    apply Quotient.sound
    change d.val * (n.val * d.val)⁻¹ ∈ MF
    rw [show d.val * (n.val * d.val)⁻¹ = n.val⁻¹ by group]
    exact MF.inv_mem hn

/-- The action of `W(M)` on the classes, as a homomorphism to the permutations. -/
def weylAction (GF MF : Subgroup G) (θ : G ≃* G) :
    WeylGroup GF MF →* Equiv.Perm (TwistedClass GF MF θ) :=
  QuotientGroup.lift _ (MulAction.toPermHom _ _) fun n hn => by
    rw [Subgroup.mem_subgroupOf] at hn
    rw [MonoidHom.mem_ker]
    ext q
    exact smul_eq_of_mem n hn q

/-- **`W(M)` acts on `W^{G̃}(M)`** by `[n] · [u] = [n u]`. -/
instance : MulAction (WeylGroup GF MF) (TwistedClass GF MF θ) :=
  MulAction.compHom _ (weylAction GF MF θ)

theorem weyl_smul_mk (n : rationalNormalizer GF MF) (q : TwistedClass GF MF θ) :
    (n : WeylGroup GF MF) • q = n • q :=
  rfl

/-- The action of `W(M)` on the classes is transitive. -/
instance : MulAction.IsPretransitive (WeylGroup GF MF) (TwistedClass GF MF θ) where
  exists_smul_eq p q := by
    induction p using Quotient.inductionOn with
    | h d =>
    induction q using Quotient.inductionOn with
    | h e =>
      refine ⟨((⟨e.val * d.val⁻¹, mul_inv_mem_rationalNormalizer d.2 e.2⟩ :
        rationalNormalizer GF MF) : WeylGroup GF MF), ?_⟩
      rw [weyl_smul_mk, smul_mk]
      apply Quotient.sound
      change e.val * (e.val * d.val⁻¹ * d.val)⁻¹ ∈ MF
      rw [show e.val * (e.val * d.val⁻¹ * d.val)⁻¹ = 1 by group]
      exact MF.one_mem

/-- The action of `W(M)` on the classes is free. -/
theorem eq_one_of_smul_eq (w : WeylGroup GF MF) (q : TwistedClass GF MF θ) (h : w • q = q) :
    w = 1 := by
  induction w using QuotientGroup.induction_on with
  | H n =>
  induction q using Quotient.inductionOn with
  | h d =>
    rw [weyl_smul_mk, smul_mk] at h
    have hr : d.val * (n.val * d.val)⁻¹ ∈ MF := Quotient.exact h
    rw [show d.val * (n.val * d.val)⁻¹ = n.val⁻¹ by group] at hr
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    simpa using MF.inv_mem hr

/-- **The torsor**: a base class `q₀` identifies `W(M)` with `W^{G̃}(M)` by `w ↦ w · q₀`. -/
def torsorEquiv (q₀ : TwistedClass GF MF θ) : WeylGroup GF MF ≃ TwistedClass GF MF θ :=
  Equiv.ofBijective (· • q₀) ⟨fun w w' h => by
    have h' : (w'⁻¹ * w) • q₀ = q₀ := by
      rw [mul_smul]
      exact inv_smul_eq_iff.mpr h
    exact (inv_mul_eq_one.mp (eq_one_of_smul_eq _ q₀ h')).symm,
    fun q => MulAction.exists_smul_eq (WeylGroup GF MF) q₀ q⟩

theorem torsorEquiv_apply (q₀ : TwistedClass GF MF θ) (w : WeylGroup GF MF) :
    torsorEquiv q₀ w = w • q₀ :=
  rfl

/-- **There are `w(M)` classes** `u` modulo `M(F)` as soon as there is one. -/
theorem nat_card_twistedClass [Nonempty (TwistedClass GF MF θ)] :
    Nat.card (TwistedClass GF MF θ) = weylOrder GF MF := by
  rw [← nat_card_weylGroup GF MF]
  exact (Nat.card_congr (torsorEquiv (Classical.arbitrary _))).symm

/-- **`u` modulo `M(F)` on the right**: `[u m] = [u]` for `m ∈ M(F)`, where `u m = d θ(m) θ`. -/
theorem mul_apply_mem_twistedNormalizer (hMF : MF ≤ GF) {d m : G}
    (hd : d ∈ twistedNormalizer GF MF θ) (hm : m ∈ MF) : d * θ m ∈ twistedNormalizer GF MF θ := by
  have hdm : d * θ m * d⁻¹ ∈ MF := ((mem_twistedNormalizer_iff.mp hd).2 m).1 hm
  rw [show d * θ m = (d * θ m * d⁻¹) * d by group]
  exact mul_mem_twistedNormalizer (mem_rationalNormalizer_iff.mpr
    ⟨Subgroup.mem_normalizer_iff.mp (MF.le_normalizer hdm), hMF hdm⟩) hd

theorem mk_mul_apply (hMF : MF ≤ GF) (d : twistedNormalizer GF MF θ) {m : G} (hm : m ∈ MF) :
    (⟦⟨d.val * θ m, mul_apply_mem_twistedNormalizer hMF d.2 hm⟩⟧ : TwistedClass GF MF θ) =
      ⟦d⟧ := by
  apply Quotient.sound
  change d.val * (d.val * θ m)⁻¹ ∈ MF
  rw [show d.val * (d.val * θ m)⁻¹ = (d.val * θ m * d.val⁻¹)⁻¹ by group]
  exact MF.inv_mem (((mem_twistedNormalizer_iff.mp d.2).2 m).1 hm)

end Torsor

section Conjugation

variable {G : Type uG} [Group G] {GF MF : Subgroup G} {θ : G ≃* G}

/-- **Conjugation** `u ↦ n u n⁻¹`, that is `dθ ↦ n d θ(n)⁻¹ θ`, by `n ∈ Norm_{G(F)}(M(F))`
preserves the twisted normalizers when `θ` preserves `G(F)`. -/
theorem conj_mem_twistedNormalizer (hθ : ∀ x ∈ GF, θ x ∈ GF) {n d : G}
    (hn : n ∈ rationalNormalizer GF MF) (hd : d ∈ twistedNormalizer GF MF θ) :
    n * d * (θ n)⁻¹ ∈ twistedNormalizer GF MF θ := by
  rw [mem_twistedNormalizer_iff] at hd ⊢
  obtain ⟨hnN, hnGF⟩ := mem_rationalNormalizer_iff.mp hn
  refine ⟨GF.mul_mem (GF.mul_mem hnGF hd.1) (GF.inv_mem (hθ n hnGF)), fun x => ?_⟩
  have hx : x ∈ MF ↔ n⁻¹ * x * n ∈ MF := by
    rw [hnN (n⁻¹ * x * n), show n * (n⁻¹ * x * n) * n⁻¹ = x by group]
  rw [hx, hd.2 (n⁻¹ * x * n), hnN (d * θ (n⁻¹ * x * n) * d⁻¹),
    show n * d * (θ n)⁻¹ * θ x * (n * d * (θ n)⁻¹)⁻¹ =
      n * (d * θ (n⁻¹ * x * n) * d⁻¹) * n⁻¹ by simp only [map_mul, map_inv]; group]

/-- Conjugation of the classes by `n ∈ Norm_{G(F)}(M(F))`: `[u] ↦ [n u n⁻¹]`. -/
def twistedConj (hθ : ∀ x ∈ GF, θ x ∈ GF) (n : rationalNormalizer GF MF) :
    TwistedClass GF MF θ → TwistedClass GF MF θ :=
  Quotient.map' (fun d => ⟨n.val * d.val * (θ n.val)⁻¹, conj_mem_twistedNormalizer hθ n.2 d.2⟩)
    fun d e h => by
      change e.val * d.val⁻¹ ∈ MF at h
      change n.val * e.val * (θ n.val)⁻¹ * (n.val * d.val * (θ n.val)⁻¹)⁻¹ ∈ MF
      rw [show n.val * e.val * (θ n.val)⁻¹ * (n.val * d.val * (θ n.val)⁻¹)⁻¹ =
        n.val * (e.val * d.val⁻¹) * n.val⁻¹ by group]
      exact ((mem_rationalNormalizer_iff.mp n.2).1 _).1 h

theorem twistedConj_mk (hθ : ∀ x ∈ GF, θ x ∈ GF) (n : rationalNormalizer GF MF)
    (d : twistedNormalizer GF MF θ) :
    twistedConj hθ n ⟦d⟧ =
      ⟦⟨n.val * d.val * (θ n.val)⁻¹, conj_mem_twistedNormalizer hθ n.2 d.2⟩⟧ :=
  rfl

/-- Conjugation by `M(F)` fixes the classes. -/
theorem twistedConj_of_mem (hθ : ∀ x ∈ GF, θ x ∈ GF) (n : rationalNormalizer GF MF)
    (hn : n.val ∈ MF) (q : TwistedClass GF MF θ) : twistedConj hθ n q = q := by
  induction q using Quotient.inductionOn with
  | h d =>
    rw [twistedConj_mk]
    apply Quotient.sound
    change d.val * (n.val * d.val * (θ n.val)⁻¹)⁻¹ ∈ MF
    rw [show d.val * (n.val * d.val * (θ n.val)⁻¹)⁻¹ = (d.val * θ n.val * d.val⁻¹) * n.val⁻¹ by
      group]
    exact MF.mul_mem (((mem_twistedNormalizer_iff.mp d.2).2 n.val).1 hn) (MF.inv_mem hn)

end Conjugation

section Determinant

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem quotientDet_comp (W : Submodule ℝ V) (f g : V →ₗ[ℝ] V) (h : W ≤ W.comap (f ∘ₗ g))
    (hf : W ≤ W.comap f) (hg : W ≤ W.comap g) :
    quotientDet W (f ∘ₗ g) h = quotientDet W f hf * quotientDet W g hg := by
  rw [quotientDet, Submodule.mapQ_comp (p₂ := W) (p₃ := W) (f := g) (g := f) (hf := hg) (hg := hf),
    LinearMap.det_comp]
  rfl

theorem quotientDet_id (W : Submodule ℝ V) (h : W ≤ W.comap LinearMap.id) :
    quotientDet W LinearMap.id h = 1 := by
  rw [quotientDet, Submodule.mapQ_id, LinearMap.det_id]

/-- The determinant on `V/W` is invariant under conjugation `e ↦ a e b` with `a b = 1`. -/
theorem quotientDet_conj (W : Submodule ℝ V) (a b e : V →ₗ[ℝ] V) (hab : a ∘ₗ b = LinearMap.id)
    (ha : W ≤ W.comap a) (hb : W ≤ W.comap b) (he : W ≤ W.comap e)
    (h : W ≤ W.comap (a ∘ₗ e ∘ₗ b)) :
    quotientDet W (a ∘ₗ e ∘ₗ b) h = quotientDet W e he := by
  have heb : W ≤ W.comap (e ∘ₗ b) := fun w hw => he (hb hw)
  have h1 : quotientDet W a ha * quotientDet W b hb = 1 := by
    rw [← quotientDet_comp W a b (fun w hw => ha (hb hw)) ha hb,
      quotientDet_congr W hab _ (fun w hw => hw), quotientDet_id]
  rw [quotientDet_comp W a (e ∘ₗ b) h ha heb, quotientDet_comp W e b heb he hb]
  linear_combination quotientDet W e he * h1

end Determinant

section Invariance

variable {G : Type uG} [Group G] {GF : Subgroup G} {θ : G ≃* G}

/-- **Compatibility of the actions on `𝔞_M`**: the action `ρ` of `Norm_{G(F)}(M(F))` on `𝔞_M`
preserves `𝔞_G`, and the action of the twisted normalizers satisfies `(n u)_* = ρ(n) u_*` and
`(u n)_* = u_* ρ(n)`, where `u n = d θ(n) θ` for `u = dθ`. -/
structure LeviDatum.WeylCompatible (L : LeviDatum G GF θ)
    (ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)) : Prop where
  le_comap : ∀ n, L.aG ≤ L.aG.comap (ρ n)
  act_left : ∀ n : rationalNormalizer GF L.MF, ∀ d ∈ twistedNormalizer GF L.MF θ,
    L.act (n.val * d) = ρ n ∘ₗ L.act d
  act_right : ∀ n : rationalNormalizer GF L.MF, ∀ d ∈ twistedNormalizer GF L.MF θ,
    L.act (d * θ n.val) = L.act d ∘ₗ ρ n

/-- **`det(u - 1 | 𝔞_M/𝔞_G)` is invariant under conjugation** by `Norm_{G(F)}(M(F))`. -/
theorem LeviDatum.det_conj (L : LeviDatum G GF θ)
    {ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)} (hρ : L.WeylCompatible ρ)
    (n : rationalNormalizer GF L.MF) {d : G} (hd : d ∈ twistedNormalizer GF L.MF θ) :
    L.det (n.val * d * (θ n.val)⁻¹) = L.det d := by
  have h1 : L.act (n.val * d * (θ n.val)⁻¹) = ρ n * L.act d * ρ n⁻¹ := by
    rw [← map_inv θ, show (n.val)⁻¹ = ((n⁻¹ : rationalNormalizer GF L.MF) : G) from rfl,
      hρ.act_right n⁻¹ _ (mul_mem_twistedNormalizer n.2 hd), hρ.act_left n d hd]
    rfl
  have hact : L.act (n.val * d * (θ n.val)⁻¹) - 1 = ρ n ∘ₗ (L.act d - 1) ∘ₗ ρ n⁻¹ := by
    rw [h1]
    show _ = ρ n * (L.act d - 1) * ρ n⁻¹
    rw [mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have hab : ρ n ∘ₗ ρ n⁻¹ = LinearMap.id := by
    show ρ n * ρ n⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  have he := L.act_aG d
  have hc : L.aG ≤ L.aG.comap (ρ n ∘ₗ (L.act d - 1) ∘ₗ ρ n⁻¹) :=
    fun w hw => hρ.le_comap n (he (hρ.le_comap n⁻¹ hw))
  rw [LeviDatum.det, LeviDatum.det, quotientDet_congr L.aG hact (L.act_aG _) hc]
  exact quotientDet_conj L.aG _ _ _ hab (hρ.le_comap n) (hρ.le_comap n⁻¹) he hc

theorem LeviDatum.classDet_twistedConj (L : LeviDatum G GF θ) (hθ : ∀ x ∈ GF, θ x ∈ GF)
    {ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)} (hρ : L.WeylCompatible ρ)
    (n : rationalNormalizer GF L.MF) (q : TwistedClass GF L.MF θ) :
    L.classDet (twistedConj hθ n q) = L.classDet q := by
  induction q using Quotient.inductionOn with
  | h d => exact L.det_conj hρ n d.2

/-- **The coefficient is invariant under conjugation** by `Norm_{G(F)}(M(F))`. -/
theorem LeviDatum.coefficient_twistedConj (L : LeviDatum G GF θ) (hθ : ∀ x ∈ GF, θ x ∈ GF)
    {ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)} (hρ : L.WeylCompatible ρ)
    (n : rationalNormalizer GF L.MF) (q : TwistedClass GF L.MF θ) :
    L.coefficient (twistedConj hθ n q) = L.coefficient q := by
  rw [LeviDatum.coefficient, LeviDatum.coefficient, L.classDet_twistedConj hθ hρ]

/-- **Regularity is invariant under conjugation**: conjugation by `n ∈ Norm_{G(F)}(M(F))` as a
map of the regular classes. -/
def RegularClass.twistedConj {L : LeviDatum G GF θ} (hθ : ∀ x ∈ GF, θ x ∈ GF)
    {ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)} (hρ : L.WeylCompatible ρ)
    (n : rationalNormalizer GF L.MF) (q : RegularClass L) : RegularClass L :=
  ⟨ProperLevi.twistedConj hθ n q.val, by rw [L.classDet_twistedConj hθ hρ]; exact q.property⟩

theorem RegularClass.twistedConj_val {L : LeviDatum G GF θ} (hθ : ∀ x ∈ GF, θ x ∈ GF)
    {ρ : rationalNormalizer GF L.MF →* Module.End ℝ (Fin L.dim → ℝ)} (hρ : L.WeylCompatible ρ)
    (n : rationalNormalizer GF L.MF) (q : RegularClass L) :
    (q.twistedConj hθ hρ n).val = ProperLevi.twistedConj hθ n q.val :=
  rfl

end Invariance

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
