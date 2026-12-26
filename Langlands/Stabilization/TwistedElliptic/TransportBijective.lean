import Langlands.Stabilization.TwistedElliptic.CochainTransport

/-! # Transports with bijective components are bijective on classes -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}
  (φ : D.Transport E)

theorem isLocallyConstant_U (b : Γ → D.B) (hb : IsLocallyConstant b) :
    IsLocallyConstant fun p : Γ × Γ => φ.U p.1 (b p.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  filter_upwards [(hb.comp_continuous (continuous_snd (X := Γ))).eventually_eq p,
    ((φ.lcU (b p.2)).comp_continuous (continuous_fst (Y := Γ))).eventually_eq p]
    with q hq hσ
  change b q.2 = b p.2 at hq
  rw [hq]
  exact hσ

/-- The corrected map on triples is triangular, so it is injective when the
three components are. -/
theorem triples_injective (ha : Function.Injective φ.a) (hb : Function.Injective φ.b)
    (hc : Function.Injective φ.c) : Function.Injective φ.triples := by
  rw [injective_iff_map_eq_one]
  rintro ⟨x, y, z⟩ h
  have h3 : φ.c z = 1 := congrArg (fun t : E.Triples => t.2.2) h
  obtain rfl : z = 1 := hc (h3.trans (map_one φ.c).symm)
  obtain rfl : y = 1 := by
    funext σ
    have h2 : φ.b (y σ) * φ.V σ 1 = 1 := congrFun (congrArg (fun t : E.Triples => t.2.1) h) σ
    rw [map_one, mul_one] at h2
    exact hb (h2.trans (map_one φ.b).symm)
  obtain rfl : x = 1 := by
    funext p
    have h1 : φ.a (x p) * φ.U p.1 1 * φ.W p.1 p.2 1 = 1 :=
      congrFun (congrArg (fun t : E.Triples => t.1) h) p
    rw [map_one, map_one, mul_one, mul_one] at h1
    exact ha (h1.trans (map_one φ.a).symm)
  rfl

/-- The defect of the last cocycle equation is carried to the defect of its
image. -/
theorem defect_C (y : Γ → D.B) (z : D.C) (σ : Γ) :
    φ.c (D.γ σ z / (D.g (y σ) * z)) =
      E.γ σ (φ.c z) / (E.g (φ.b (y σ) * φ.V σ z) * φ.c z) := by
  simp only [map_div, map_mul, φ.actC, φ.squareG]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- The defect of the middle cocycle equation is carried to the defect of
its image once the last equation holds. -/
theorem defect_B (x : Γ × Γ → D.A) (y : Γ → D.B) (z : D.C)
    (dc : ∀ σ, D.γ σ z = D.g (y σ) * z) (σ τ : Γ) :
    φ.b (D.β σ (y τ) * y σ / (D.f (x (σ, τ)) * y (σ * τ))) =
      E.β σ (φ.b (y τ) * φ.V τ z) * (φ.b (y σ) * φ.V σ z) /
        (E.f (φ.a (x (σ, τ)) * φ.U σ (y τ) * φ.W σ τ z) *
          (φ.b (y (σ * τ)) * φ.V (σ * τ) z)) := by
  simp only [map_div, map_mul, φ.actB, φ.actV, φ.squareF, dc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- The defect of the first cocycle equation is carried to the defect of its
image once the other two equations hold. -/
theorem defect_A (x : Γ × Γ → D.A) (y : Γ → D.B) (z : D.C)
    (dc : ∀ σ, D.γ σ z = D.g (y σ) * z)
    (db : ∀ σ τ, D.β σ (y τ) * y σ = D.f (x (σ, τ)) * y (σ * τ)) (σ τ υ : Γ) :
    φ.a (D.α σ (x (τ, υ)) * x (σ, τ * υ) / (x (σ * τ, υ) * x (σ, τ))) =
      E.α σ (φ.a (x (τ, υ)) * φ.U τ (y υ) * φ.W τ υ z) *
          (φ.a (x (σ, τ * υ)) * φ.U σ (y (τ * υ)) * φ.W σ (τ * υ) z) /
        ((φ.a (x (σ * τ, υ)) * φ.U (σ * τ) (y υ) * φ.W (σ * τ) υ z) *
          (φ.a (x (σ, τ)) * φ.U σ (y τ) * φ.W σ τ z)) := by
  have hf : D.f (x (τ, υ)) = D.β τ (y υ) * y τ / y (τ * υ) :=
    eq_div_of_mul_eq' (db τ υ).symm
  simp only [map_div, map_mul, φ.actA, φ.actU, φ.actW, dc, hf]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- A transport whose three components are bijective induces a bijection on
degree-zero classes. -/
theorem onH0_bijective (ha : Function.Bijective φ.a) (hb : Function.Bijective φ.b)
    (hc : Function.Bijective φ.c) : Function.Bijective φ.onH0 := by
  have hinj := φ.triples_injective ha.1 hb.1 hc.1
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    induction w using QuotientGroup.induction_on with
    | H x =>
    change (QuotientGroup.mk (φ.cycles x) : E.H0) = 1 at hw
    rw [QuotientGroup.eq_one_iff] at hw
    change ∃ y, E.boundary y = φ.triples x.val at hw
    obtain ⟨⟨u', v'⟩, huv⟩ := hw
    obtain ⟨v, rfl⟩ := hb.2 v'
    let ainv := Function.surjInv ha.2
    let u : LocallyConstant Γ D.A :=
      ⟨fun σ => ainv (u' σ * φ.U σ v), (u'.isLocallyConstant.mul (φ.lcU v)).comp ainv⟩
    have hl : φ.lower u v = (u', φ.b v) := by
      refine Prod.ext (LocallyConstant.ext fun σ => ?_) rfl
      change φ.a (ainv (u' σ * φ.U σ v)) / φ.U σ v = u' σ
      rw [Function.surjInv_eq ha.2, mul_div_cancel_right]
    have hbd : D.boundary (u, v) = x.val :=
      hinj ((φ.boundary u v).symm.trans ((congrArg E.boundary hl).trans huv))
    exact (QuotientGroup.eq_one_iff x).mpr ⟨(u, v), hbd⟩
  · intro w
    induction w using QuotientGroup.induction_on with
    | H x' =>
    obtain ⟨⟨t1, t2, z'⟩, hx'⟩ := x'
    have hcyc' : E.IsCycle (t1, t2, z') := hx'
    obtain ⟨ha1, hb1, da, db, dc⟩ := hcyc'
    let ainv := Function.surjInv ha.2
    let binv := Function.surjInv hb.2
    let z : D.C := Function.surjInv hc.2 z'
    let y : Γ → D.B := fun σ => binv (t2 σ / φ.V σ z)
    let x : Γ × Γ → D.A := fun p => ainv (t1 p / (φ.U p.1 (y p.2) * φ.W p.1 p.2 z))
    have hz : φ.c z = z' := Function.surjInv_eq hc.2 z'
    have hy : ∀ σ, φ.b (y σ) * φ.V σ z = t2 σ := fun σ => by
      change φ.b (binv (t2 σ / φ.V σ z)) * φ.V σ z = t2 σ
      rw [Function.surjInv_eq hb.2, div_mul_cancel]
    have hx : ∀ p, φ.a (x p) * φ.U p.1 (y p.2) * φ.W p.1 p.2 z = t1 p := fun p => by
      change φ.a (ainv (t1 p / (φ.U p.1 (y p.2) * φ.W p.1 p.2 z))) * φ.U p.1 (y p.2) *
        φ.W p.1 p.2 z = t1 p
      rw [Function.surjInv_eq ha.2, mul_assoc, div_mul_cancel]
    have lcy : IsLocallyConstant y := (hb1.div (φ.lcV z)).comp binv
    have lcx : IsLocallyConstant x :=
      (ha1.div ((φ.isLocallyConstant_U y lcy).mul (φ.lcW z))).comp ainv
    have dc' : ∀ σ, D.γ σ z = D.g (y σ) * z := fun σ => by
      have h := φ.defect_C y z σ
      rw [hy, hz, dc σ, div_self'] at h
      exact div_eq_one.mp (hc.1 (h.trans (map_one φ.c).symm))
    have db' : ∀ σ τ, D.β σ (y τ) * y σ = D.f (x (σ, τ)) * y (σ * τ) := fun σ τ => by
      have h := φ.defect_B x y z dc' σ τ
      rw [hy, hy, hy, hx, db σ τ, div_self'] at h
      exact div_eq_one.mp (hb.1 (h.trans (map_one φ.b).symm))
    have da' : ∀ σ τ υ, D.α σ (x (τ, υ)) * x (σ, τ * υ) = x (σ * τ, υ) * x (σ, τ) :=
      fun σ τ υ => by
        have h := φ.defect_A x y z dc' db' σ τ υ
        rw [hx, hx, hx, hx, da σ τ υ, div_self'] at h
        exact div_eq_one.mp (ha.1 (h.trans (map_one φ.a).symm))
    have hcyc : D.IsCycle (x, y, z) := ⟨lcx, lcy, da', db', dc'⟩
    refine ⟨QuotientGroup.mk ⟨(x, y, z), hcyc⟩, ?_⟩
    change (QuotientGroup.mk (φ.cycles ⟨(x, y, z), hcyc⟩) : E.H0) = QuotientGroup.mk _
    congr 1
    apply Subtype.ext
    change φ.triples (x, y, z) = (t1, t2, z')
    change ((fun p => φ.a (x p) * φ.U p.1 (y p.2) * φ.W p.1 p.2 z),
      (fun σ => φ.b (y σ) * φ.V σ z), φ.c z) = (t1, t2, z')
    rw [hz]
    congr 1
    · exact funext hx
    · exact Prod.ext (funext hy) rfl

end Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport
