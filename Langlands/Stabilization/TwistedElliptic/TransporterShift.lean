import Langlands.Stabilization.TwistedElliptic.TransporterClassAlgebra

/-! # Left translation of a transporter by the stable group

In the abstract frame of `TransporterClassAlgebra`, left multiplication of a
transporter `x` by `ι(k₀) s₀` with `k₀` in the simply connected stable group
and `s₀` in the stable torus transforms a factorization of `x` into one of the
translate, for which the same defect cochains solve the two defect equations.
Hence the class attached to the transporter does not change. -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

namespace TransporterAlgebra

universe u

namespace Frame

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {Φ : Frame Γ}

variable (Φ) in
/-- Stable lifted conjugation by the image of a point of the stable torus, as an
endomorphism. -/
def Sd (s : Φ.S) : Φ.CI →* Φ.CI where
  toFun a := Classical.choose (Φ.LS_exists s a)
  map_one' := by
    show Classical.choose (Φ.LS_exists s 1) = 1
    have h1 := Classical.choose_spec (Φ.LS_exists s 1)
    have h3 := Φ.LS_mul h1 h1
    rw [mul_one] at h3
    have h2 := Φ.LS_unique h1 h3
    exact mul_left_cancel (h2.symm.trans (mul_one _).symm)
  map_mul' a b := Φ.LS_unique (Classical.choose_spec (Φ.LS_exists s (a * b)))
    (Φ.LS_mul (Classical.choose_spec (Φ.LS_exists s a)) (Classical.choose_spec (Φ.LS_exists s b)))

theorem Sd_spec (s : Φ.S) (a : Φ.CI) : Φ.LS (Φ.tH (Φ.sT s)) a (Φ.Sd s a) :=
  Classical.choose_spec (Φ.LS_exists s a)

theorem Sd_eq {s : Φ.S} {a b : Φ.CI} (h : Φ.LS (Φ.tH (Φ.sT s)) a b) : Φ.Sd s a = b :=
  Φ.LS_unique (Sd_spec s a) h

theorem Sd_mul (s s' : Φ.S) (a : Φ.CI) : Φ.Sd (s * s') a = Φ.Sd s (Φ.Sd s' a) :=
  Sd_eq (by rw [map_mul, map_mul]; exact Φ.LS_comp (Φ.sT_NS s) (Sd_spec s' a) (Sd_spec s _))

theorem Sd_sS (s : Φ.S) (e : Φ.Ssc) : Φ.Sd s (Φ.sS e) = Φ.sS e :=
  Sd_eq (Φ.LS_torus s e)

theorem Sd_act {σ : Γ} {s s' : Φ.S} (h : Φ.sT s' = Φ.aT σ (Φ.sT s)) (a : Φ.CI) :
    Φ.aCI σ (Φ.Sd s a) = Φ.Sd s' (Φ.aCI σ a) :=
  (Sd_eq (by rw [h, Φ.tH_act]; exact Φ.LS_act σ (Sd_spec s a))).symm

theorem Sd_inner {s : Φ.S} {m : Φ.H} {c : Φ.CI} (hm : m ∈ Φ.ZS)
    (h : Φ.tH (Φ.sT s) = m * Φ.ι c) (a : Φ.CI) : Φ.Sd s a = c * a * c⁻¹ :=
  Sd_eq (by rw [h]; exact Φ.LS_neutral hm (Φ.LS_inner c a))

theorem ι_Sd (s : Φ.S) (a : Φ.CI) :
    Φ.ι (Φ.Sd s a) = Φ.tH (Φ.sT s) * Φ.ι a * (Φ.tH (Φ.sT s))⁻¹ :=
  Φ.LS_image (Sd_spec s a)

theorem lift_Sd (s : Φ.S) (a : Φ.CI) : Φ.lift (Φ.Sd s a) = Φ.Ad (Φ.sT s) (Φ.lift a) :=
  (Ad_eq (Φ.LA_stable (Sd_spec s a))).symm

theorem tH_comm (a b : Φ.T) : Φ.tH a * Φ.tH b = Φ.tH b * Φ.tH a := by
  rw [← map_mul, mul_comm, map_mul]

/-- The discrepancy of a left translate. -/
theorem discrepancy_mul (h x : Φ.H) (σ : Γ) :
    Φ.discrepancy (h * x) σ = h * Φ.discrepancy x σ * (Φ.aH σ h)⁻¹ := by
  simp only [discrepancy, map_mul, mul_inv_rev]
  group

/-- The data of a left translation: a Galois action on the stable torus compatible
with the one on `T`, and a translating element `ι(k₀) s₀` whose toral part has a
locally constant orbit map. -/
structure Shift (Φ : Frame Γ) where
  aS : Γ →* Monoid.End Φ.S
  sT_act : ∀ σ s, Φ.sT (aS σ s) = Φ.aT σ (Φ.sT s)
  k₀ : Φ.CI
  s₀ : Φ.S
  lc : IsLocallyConstant fun σ => aS σ s₀

namespace Shift

variable (E : Φ.Shift)

/-- The translating element of the enlarged group. -/
def elem : Φ.H := Φ.ι E.k₀ * Φ.tH (Φ.sT E.s₀)

theorem aH_elem (σ : Γ) :
    Φ.aH σ E.elem = Φ.ι (Φ.aCI σ E.k₀) * Φ.tH (Φ.sT (E.aS σ E.s₀)) := by
  rw [elem, map_mul, ← Φ.ι_act, E.sT_act, Φ.tH_act]

theorem aS_mul_apply (σ τ : Γ) (s : Φ.S) : E.aS (σ * τ) s = E.aS σ (E.aS τ s) := by
  rw [map_mul]
  rfl

end Shift

namespace Fact

variable {x : Φ.H} (A : Φ.Fact x) (E : Φ.Shift)

/-- The toral factor of the discrepancy of the translate. -/
def shiftS (σ : Γ) : Φ.S := E.s₀ * A.s σ * (E.aS σ E.s₀)⁻¹

/-- The simply connected factor of the discrepancy of the translate. -/
def shiftK (σ : Γ) : Φ.CI :=
  E.k₀ * Φ.Sd E.s₀ (A.k σ) * Φ.Sd (A.shiftS E σ) (Φ.aCI σ E.k₀)⁻¹

theorem shiftS_lc : IsLocallyConstant (A.shiftS E) :=
  ((A.s_cont.comp fun s => E.s₀ * s).comp₂ E.lc fun a b => a * b⁻¹)

theorem shiftK_lc : IsLocallyConstant (A.shiftK E) :=
  (A.k_cont.comp fun c => E.k₀ * Φ.Sd E.s₀ c).comp₂
    ((A.shiftS_lc E).comp₂ (Φ.aCI_lc E.k₀) fun s c => Φ.Sd s c⁻¹) (· * ·)

theorem shift_point_eq :
    E.elem * x = Φ.π (Φ.lift E.k₀ * Φ.Ad (Φ.sT E.s₀) A.X) * Φ.tH (Φ.sT E.s₀ * A.t) := by
  calc E.elem * x = E.elem * (Φ.π A.X * Φ.tH A.t) := congrArg _ A.point_eq
    _ = _ := by
      rw [Shift.elem, map_mul, Φ.π_lift, π_Ad, map_mul]
      group

theorem shift_discrepancy_eq (σ : Γ) :
    Φ.discrepancy (E.elem * x) σ =
      Φ.cP (A.b σ) * Φ.ι (A.shiftK E σ) * Φ.tH (Φ.sT (A.shiftS E σ)) := by
  have hb : Φ.cP (A.b σ) * Φ.ι E.k₀ = Φ.ι E.k₀ * Φ.cP (A.b σ) :=
    (commute_ZS (Φ.ZJ_cP _ (A.centerJ σ)) E.k₀).eq
  have hb' : Φ.cP (A.b σ) * Φ.tH (Φ.sT E.s₀) = Φ.tH (Φ.sT E.s₀) * Φ.cP (A.b σ) := by
    rw [← A.tH_β, tH_comm]
  have hs : Φ.tH (Φ.sT (A.shiftS E σ)) =
      Φ.tH (Φ.sT E.s₀) * Φ.tH (Φ.sT (A.s σ)) * (Φ.tH (Φ.sT (E.aS σ E.s₀)))⁻¹ := by
    simp only [shiftS, map_mul, map_inv]
  rw [discrepancy_mul, A.discrepancy_eq, E.aH_elem, shiftK, map_mul, map_mul, ι_Sd, ι_Sd,
    map_inv, hs, Shift.elem]
  calc Φ.ι E.k₀ * Φ.tH (Φ.sT E.s₀) *
        (Φ.cP (A.b σ) * Φ.ι (A.k σ) * Φ.tH (Φ.sT (A.s σ))) *
        (Φ.ι (Φ.aCI σ E.k₀) * Φ.tH (Φ.sT (E.aS σ E.s₀)))⁻¹
      = (Φ.ι E.k₀ * Φ.tH (Φ.sT E.s₀) * Φ.cP (A.b σ)) * Φ.ι (A.k σ) * Φ.tH (Φ.sT (A.s σ)) *
          (Φ.tH (Φ.sT (E.aS σ E.s₀)))⁻¹ * (Φ.ι (Φ.aCI σ E.k₀))⁻¹ := by group
    _ = (Φ.cP (A.b σ) * Φ.ι E.k₀ * Φ.tH (Φ.sT E.s₀)) * Φ.ι (A.k σ) *
          Φ.tH (Φ.sT (A.s σ)) * (Φ.tH (Φ.sT (E.aS σ E.s₀)))⁻¹ *
          (Φ.ι (Φ.aCI σ E.k₀))⁻¹ := by
        rw [mul_assoc (Φ.ι E.k₀), ← hb', ← mul_assoc, ← hb]
    _ = _ := by group

/-- The factorization of the translate `ι(k₀) s₀ x`. -/
def shift : Φ.Fact (E.elem * x) where
  U := A.U
  z := A.z
  U_cont := A.U_cont
  z_cont := A.z_cont
  central := A.central
  twist_eq := A.twist_eq
  X := Φ.lift E.k₀ * Φ.Ad (Φ.sT E.s₀) A.X
  t := Φ.sT E.s₀ * A.t
  point_eq := A.shift_point_eq E
  b := A.b
  k := A.shiftK E
  s := A.shiftS E
  b_cont := A.b_cont
  k_cont := A.shiftK_lc E
  s_cont := A.shiftS_lc E
  centerJ := A.centerJ
  discrepancy_eq := A.shift_discrepancy_eq E

/-- The same defect cochain solves the stable equation of the translate. -/
theorem shift_stable {d : Γ × Γ → Φ.Ssc} (hd : A.StableEquation d) :
    (A.shift E).StableEquation d := by
  intro σ τ
  refine ⟨Φ.Sd (A.shiftS E σ) (Φ.aCI σ (A.shiftK E τ)), Sd_spec _ _, ?_⟩
  change A.shiftK E σ * Φ.Sd (A.shiftS E σ) (Φ.aCI σ (A.shiftK E τ)) * Φ.sS (d (σ, τ)) =
    A.shiftK E (σ * τ)
  obtain ⟨y, hy, he⟩ := hd σ τ
  have hy' := Sd_eq hy
  subst hy'
  obtain ⟨m, hm, hmeq⟩ := A.stable_image_mul hy he
  -- the toral defect `e` acts as conjugation by `sS d`
  set e : Φ.S := A.s σ * E.aS σ (A.s τ) * (A.s (σ * τ))⁻¹ with he_def
  have hX : Φ.tH (Φ.sT (A.s σ)) * Φ.aH σ (Φ.tH (Φ.sT (A.s τ))) =
      m⁻¹ * (Φ.ι (Φ.sS (d (σ, τ))) * Φ.tH (Φ.sT (A.s (σ * τ)))) := by
    rw [hmeq]
    group
  have hte : Φ.tH (Φ.sT e) = m⁻¹ * Φ.ι (Φ.sS (d (σ, τ))) := by
    rw [he_def]
    simp only [map_mul, map_inv]
    rw [E.sT_act, Φ.tH_act, hX]
    group
  have hinner := Sd_inner (Φ.ZS.inv_mem hm) hte
  -- the toral factors
  have hS1 : A.shiftS E σ * E.aS σ E.s₀ = E.s₀ * A.s σ := by
    simp only [shiftS]; group
  have hS2 : A.shiftS E σ * E.aS σ (A.shiftS E τ) = e * A.shiftS E (σ * τ) := by
    simp only [shiftS, he_def, map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have hact : Φ.aCI σ (A.shiftK E τ) = Φ.aCI σ E.k₀ * Φ.Sd (E.aS σ E.s₀) (Φ.aCI σ (A.k τ)) *
      Φ.Sd (E.aS σ (A.shiftS E τ)) (Φ.aCI (σ * τ) E.k₀)⁻¹ := by
    rw [shiftK, map_mul, map_mul, Sd_act (E.sT_act σ E.s₀), Sd_act (E.sT_act σ _), map_inv,
      ← act_mul_apply]
  have hk := he
  rw [hact, map_mul, map_mul, ← Sd_mul, ← Sd_mul, hS1, hS2, Sd_mul, Sd_mul, hinner, shiftK, shiftK]
  calc E.k₀ * Φ.Sd E.s₀ (A.k σ) * Φ.Sd (A.shiftS E σ) (Φ.aCI σ E.k₀)⁻¹ *
        (Φ.Sd (A.shiftS E σ) (Φ.aCI σ E.k₀) *
          Φ.Sd E.s₀ (Φ.Sd (A.s σ) (Φ.aCI σ (A.k τ))) *
          (Φ.sS (d (σ, τ)) * Φ.Sd (A.shiftS E (σ * τ)) (Φ.aCI (σ * τ) E.k₀)⁻¹ *
            (Φ.sS (d (σ, τ)))⁻¹)) * Φ.sS (d (σ, τ))
      = E.k₀ * Φ.Sd E.s₀ (A.k σ * Φ.Sd (A.s σ) (Φ.aCI σ (A.k τ)) * Φ.sS (d (σ, τ))) *
          Φ.Sd (A.shiftS E (σ * τ)) (Φ.aCI (σ * τ) E.k₀)⁻¹ := by
        simp only [map_inv, map_mul, Sd_sS]
        group
    _ = _ := by rw [hk]

/-- The same defect cochain solves the ambient equation of the translate. -/
theorem shift_ambient {w : Γ → Φ.Tsc} (hw : A.AmbientEquation w) :
    (A.shift E).AmbientEquation w := by
  rw [ambient_iff] at hw ⊢
  intro σ
  have hρ : (A.shift E).ρ σ = A.ρ σ * Φ.sT E.s₀ * (Φ.sT (E.aS σ E.s₀))⁻¹ := by
    change A.β σ * Φ.sT (A.shiftS E σ) * (A.ζ σ)⁻¹ = A.β σ * Φ.sT (A.s σ) * (A.ζ σ)⁻¹ * _ * _
    simp only [shiftS, map_mul, map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  -- on lifts of the stable group the two toral conjugations agree
  have hlift : ∀ c : Φ.CI, Φ.Ad ((A.shift E).ρ σ) (Φ.lift c) =
      Φ.lift (Φ.Sd (A.shiftS E σ) c) := by
    intro c
    have hz : Φ.tH (A.ζ σ)⁻¹ ∈ Φ.ZA := by
      rw [map_inv, tH_ζ]
      exact Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ))
    change Φ.Ad (A.β σ * Φ.sT (A.shiftS E σ) * (A.ζ σ)⁻¹) (Φ.lift c) = _
    rw [Ad_comp, Ad_central hz, Ad_comp, ← lift_Sd]
    exact Ad_eq (by rw [tH_β]; exact Φ.LA_ZJ _ (A.centerJ σ) _)
  have hρ' : (A.shift E).ρ σ * Φ.aT σ (Φ.sT E.s₀) = Φ.sT E.s₀ * A.ρ σ := by
    rw [hρ, ← E.sT_act, inv_mul_cancel_right, mul_comm]
  change (Φ.lift E.k₀ * Φ.Ad (Φ.sT E.s₀) A.X) * Φ.Ad (Φ.sT E.s₀ * A.t) (Φ.dCG (A.U σ)) =
    Φ.lift (A.shiftK E σ) *
      Φ.Ad ((A.shift E).ρ σ) (Φ.aCG σ (Φ.lift E.k₀ * Φ.Ad (Φ.sT E.s₀) A.X)) * Φ.tT (w σ)
  rw [map_mul, ← Φ.lift_act, Ad_act, map_mul, hlift, ← Ad_comp, hρ', Ad_comp, Ad_comp,
    shiftK, map_mul, map_mul, lift_Sd, mul_assoc (Φ.lift E.k₀), ← map_mul, hw σ,
    map_mul, map_mul, Ad_tT]
  simp only [map_inv]
  group

/-- The triple of the translate is the same. -/
theorem shift_triple (d : Γ × Γ → Φ.Ssc) (w : Γ → Φ.Tsc) :
    (A.shift E).triple d w = A.triple d w := by
  change (_, _, Φ.pC (Φ.v (Φ.sT E.s₀ * A.t))) = (_, _, Φ.pC (Φ.v A.t))
  rw [map_mul, Φ.v_sT, one_mul]

/-- A class computed by a factorization of `x` is computed by the translated
factorization of `ι(k₀) s₀ x`. -/
theorem shift_represents {c : Φ.Dc.H0} (h : A.Represents c) : (A.shift E).Represents c := by
  obtain ⟨d, w, hdc, hwc, hd, hw, hcy, hc⟩ := h
  refine ⟨d, w, hdc, hwc, A.shift_stable E hd, A.shift_ambient E hw, ?_⟩
  rw [A.shift_triple E d w]
  exact ⟨hcy, hc⟩

end Fact

end Frame

end TransporterAlgebra

end Langlands.Stabilization.TwistedElliptic
