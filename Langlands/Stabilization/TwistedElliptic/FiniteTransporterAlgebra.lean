import Langlands.Stabilization.TwistedElliptic.TransporterShift

/-! # Varying the torus coordinates of a transporter -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.TransporterAlgebra.Frame

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {Φ : Frame Γ}

/-- Use the order torus times simply connected factor in the ambient group.
In this order the twisting cochain acts without any toral correction. -/
def ambientCochain (Φ : Frame Γ) (t : Φ.T) (k : Γ → Φ.CI) (w : Γ → Φ.Tsc) (σ : Γ) : Φ.CG :=
  Φ.Ad t⁻¹ (Φ.lift (k σ)) * Φ.tT (w σ)

theorem ambientCochain_lc (t : Φ.T) {k : Γ → Φ.CI} {w : Γ → Φ.Tsc}
    (hk : IsLocallyConstant k) (hw : IsLocallyConstant w) :
    IsLocallyConstant (Φ.ambientCochain t k w) :=
  ((hk.comp Φ.lift).comp (Φ.Ad t⁻¹)).mul (hw.comp Φ.tT)

theorem Ad_cancel (t : Φ.T) (g : Φ.CG) : Φ.Ad t (Φ.Ad t⁻¹ g) = g := by
  rw [← Ad_comp, mul_inv_cancel]
  exact Ad_central (by rw [map_one]; exact Φ.ZA.one_mem) g

theorem reverse_point (t : Φ.T) (g : Φ.CG) :
    Φ.tH t * Φ.π (Φ.Ad t⁻¹ g) = Φ.π g * Φ.tH t := by
  rw [π_Ad, map_inv, inv_inv]
  group

theorem forward_point (t : Φ.T) (g : Φ.CG) :
    Φ.tH t * Φ.π g = Φ.π (Φ.Ad t g) * Φ.tH t := by
  rw [π_Ad, inv_mul_cancel_right]

namespace Fact

variable {x : Φ.H} (A : Φ.Fact x)

/-- Compatibility of the toral components before projecting to adelic classes. -/
def Compatible (t : Φ.T) (s : Γ → Φ.S) (w : Γ → Φ.Tsc) : Prop :=
  ∀ σ, Φ.tH (Φ.rr (w σ) * t * (Φ.aT σ t)⁻¹) =
    Φ.cP (A.b σ) * Φ.tH (Φ.sT (s σ)) * (Φ.cP (A.z σ))⁻¹

variable {t a : Φ.T} {s r : Γ → Φ.S} {k : Γ → Φ.CI}
  {w u : Γ → Φ.Tsc} {d e : Γ × Γ → Φ.Ssc}

theorem compatible_old (hw : A.AmbientEquation w) : A.Compatible A.t A.s w := by
  intro σ
  rw [A.ambient_rr hw σ, inv_mul_cancel_right, mul_inv_cancel_right]
  exact A.tH_ρ σ

theorem compatible_mul (h : A.Compatible t s w)
    (hr : ∀ σ, Φ.sT (r σ) = Φ.rr (u σ) * a * (Φ.aT σ a)⁻¹) :
    A.Compatible (t * a) (s * r) (w * u) := by
  intro σ
  have haux : Φ.rr ((w * u) σ) * (t * a) * (Φ.aT σ (t * a))⁻¹ =
      Φ.rr (w σ) * t * (Φ.aT σ t)⁻¹ * Φ.sT (r σ) := by
    rw [Pi.mul_apply, map_mul, map_mul, hr]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [haux, map_mul, h σ, Pi.mul_apply, map_mul, map_mul]
  have hz := central_ZA (Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ)))
  rw [mul_assoc _ (Φ.cP (A.z σ))⁻¹, hz]
  simp only [mul_assoc]

/-- The new stable torus component has the required discrepancy modulo the
centralizer. The two copies of the changed point in the torus cancel. -/
theorem stable_compatibility (hd : A.StableEquation d)
    (hu : ∀ σ τ, Φ.aTsc σ (u τ) * u σ = Φ.f (e (σ, τ)) * u (σ * τ))
    (hr : ∀ σ, Φ.sT (r σ) = Φ.rr (u σ) * a * (Φ.aT σ a)⁻¹) (σ τ : Γ) :
    ∃ m ∈ Φ.ZS, Φ.ι (Φ.sS ((d * e) (σ, τ))) * Φ.tH (Φ.sT ((A.s * r) (σ * τ))) =
      m * (Φ.tH (Φ.sT ((A.s * r) σ)) * Φ.aH σ (Φ.tH (Φ.sT ((A.s * r) τ)))) := by
  obtain ⟨y, hy, he⟩ := hd σ τ
  obtain ⟨m, hm, h⟩ := A.stable_image_mul hy he
  have htor : Φ.rr (Φ.f (e (σ, τ))) * Φ.sT (r (σ * τ)) =
      Φ.sT (r σ) * Φ.aT σ (Φ.sT (r τ)) := by
    have hv := congrArg Φ.rr (hu σ τ)
    rw [map_mul, map_mul, Φ.rr_act] at hv
    rw [hr, hr, hr, ← mul_assoc, ← mul_assoc, ← hv, act_mul_apply]
    apply Additive.ofMul.injective
    simp only [map_mul, map_inv, ofMul_mul, ofMul_inv]
    abel
  have hπ (b : Φ.Ssc) : Φ.ι (Φ.sS b) = Φ.tH (Φ.rr (Φ.f b)) := by
    rw [Φ.tH_rr, Φ.tT_f, Φ.π_lift]
  rw [hπ, ← Φ.tH_act, ← map_mul, ← map_mul] at h
  refine ⟨m, hm, ?_⟩
  rw [hπ, ← Φ.tH_act, ← map_mul, ← map_mul]
  simp only [Pi.mul_apply, map_mul Φ.f, map_mul Φ.rr, map_mul Φ.sT, map_mul (Φ.aT σ)]
  rw [mul_mul_mul_comm (Φ.rr (Φ.f (d (σ, τ)))), htor,
    mul_mul_mul_comm (Φ.sT (A.s σ)), map_mul Φ.tH, h, mul_assoc, ← map_mul]

/-- Transport of the residual action to the image of the stable cover. -/
theorem compatible_action (h : A.Compatible t s w) (σ : Γ) {b c : Φ.CI}
    (hc : Φ.LS (Φ.tH (Φ.sT (s σ))) b c) :
    Φ.Ad (Φ.rr (w σ) * t * (Φ.aT σ t)⁻¹) (Φ.lift b) = Φ.lift c := by
  apply Ad_eq
  rw [h σ, ← central_ZA (Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ)))
    (Φ.cP (A.b σ) * Φ.tH (Φ.sT (s σ)))]
  exact Φ.LA_neutral (Φ.ZA.inv_mem (Φ.ZG_cP _ (A.central σ)))
    (Φ.LA_comp (Φ.LA_stable hc) (Φ.LA_ZJ _ (A.centerJ σ) c))

/-- The common right defect of the ambient cochains is computed purely
from the torus cochains. -/
theorem ambientCochain_mul (h : A.Compatible t s w)
    (hk : ∀ σ τ, ∃ y, Φ.LS (Φ.tH (Φ.sT (s σ))) (Φ.aCI σ (k τ)) y ∧
      k σ * y * Φ.sS (d (σ, τ)) = k (σ * τ)) (σ τ : Γ) :
    Φ.ambientCochain t k w σ * Φ.aCG σ (Φ.ambientCochain t k w τ) =
      Φ.ambientCochain t k w (σ * τ) *
        Φ.tT (Φ.aTsc σ (w τ) * w σ / (Φ.f (d (σ, τ)) * w (σ * τ))) := by
  obtain ⟨y, hy, he⟩ := hk σ τ
  have h1 := congrArg (Φ.Ad t⁻¹) (A.compatible_action h σ hy)
  have h2 : t⁻¹ * (Φ.rr (w σ) * t * (Φ.aT σ t)⁻¹) = Φ.rr (w σ) * (Φ.aT σ t)⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, mul_comm t⁻¹, inv_mul_cancel_right]
  rw [← Ad_comp, h2, Ad_comp, Ad_rr, ← map_inv (Φ.aT σ), Φ.lift_act, ← Ad_act] at h1
  have h3 : w (σ * τ) * (Φ.aTsc σ (w τ) * w σ / (Φ.f (d (σ, τ)) * w (σ * τ))) =
      (Φ.f (d (σ, τ)))⁻¹ * (w σ * Φ.aTsc σ (w τ)) := by
    apply Additive.ofMul.injective
    simp only [div_eq_mul_inv, ofMul_mul, ofMul_inv]
    abel
  unfold ambientCochain
  rw [map_mul (Φ.aCG σ), ← Φ.tT_act, mul_assoc _ (Φ.tT (w (σ * τ))), ← map_mul Φ.tT, h3,
    ← he, map_mul Φ.lift, map_mul Φ.lift, ← Φ.tT_f, map_mul (Φ.Ad t⁻¹), map_mul (Φ.Ad t⁻¹),
    Ad_tT, ← h1, map_mul Φ.tT, map_mul Φ.tT, map_inv Φ.tT]
  group

/-- Multiplication by the first two components of a relative cycle leaves
this right defect unchanged. -/
theorem ambientCochain_change (hd : A.StableEquation d) (hw : A.AmbientEquation w)
    (hu : ∀ σ τ, Φ.aTsc σ (u τ) * u σ = Φ.f (e (σ, τ)) * u (σ * τ))
    (h : A.Compatible t s (w * u))
    (hk : ∀ σ τ, ∃ y, Φ.LS (Φ.tH (Φ.sT (s σ))) (Φ.aCI σ (k τ)) y ∧
      k σ * y * Φ.sS ((d * e) (σ, τ)) = k (σ * τ)) (σ τ : Γ) :
    ∃ z, Φ.ambientCochain t k (w * u) σ * Φ.aCG σ (Φ.ambientCochain t k (w * u) τ) =
        Φ.ambientCochain t k (w * u) (σ * τ) * z ∧
      Φ.ambientCochain A.t A.k w σ * Φ.aCG σ (Φ.ambientCochain A.t A.k w τ) =
        Φ.ambientCochain A.t A.k w (σ * τ) * z := by
  refine ⟨_, ?_, A.ambientCochain_mul (A.compatible_old hw) hd σ τ⟩
  rw [A.ambientCochain_mul h hk]
  simp only [Pi.mul_apply, map_mul (Φ.aTsc σ), map_mul Φ.f]
  rw [mul_mul_mul_comm (Φ.aTsc σ (w τ)), hu, mul_mul_mul_comm (Φ.f (d (σ, τ))),
    mul_div_mul_right_eq_div]

/-- Changing the order of factors transforms the ambient equation to an
equation with the original geometric twist. -/
theorem ambientCochain_iff (h : A.Compatible t s w) (E : Φ.CG) (σ : Γ) :
    E * Φ.dCG (A.U σ) = Φ.ambientCochain t k w σ * Φ.aCG σ E ↔
    ∃ y v, Φ.LA (Φ.tH t) (Φ.dCG (A.U σ)) y ∧
      Φ.LA (Φ.cP (A.b σ) * Φ.tH (Φ.sT (s σ)) * (Φ.cP (A.z σ))⁻¹)
        (Φ.aCG σ (Φ.Ad t E)) v ∧
      Φ.Ad t E * y = Φ.lift (k σ) * v * Φ.tT (w σ) := by
  let r := Φ.rr (w σ) * t * (Φ.aT σ t)⁻¹
  have hv : Φ.Ad r (Φ.aCG σ (Φ.Ad t E)) * Φ.tT (w σ) =
      Φ.tT (w σ) * Φ.Ad t (Φ.aCG σ E) := by
    rw [Ad_act, ← Ad_comp, show r * Φ.aT σ t = Φ.rr (w σ) * t from inv_mul_cancel_right _ _,
      Ad_comp, Ad_rr, inv_mul_cancel_right]
  have ht : Φ.LA (Φ.cP (A.b σ) * Φ.tH (Φ.sT (s σ)) * (Φ.cP (A.z σ))⁻¹)
      (Φ.aCG σ (Φ.Ad t E)) (Φ.Ad r (Φ.aCG σ (Φ.Ad t E))) := by
    rw [← h σ]
    exact Ad_spec _ _
  have hi : Function.Injective (Φ.Ad t) := by
    intro b c hbc
    have h' := congrArg (Φ.Ad t⁻¹) hbc
    simpa only [← Ad_comp, inv_mul_cancel, Ad_central (τ := (1 : Φ.T))
      (by rw [map_one]; exact Φ.ZA.one_mem)] using h'
  rw [← hi.eq_iff, ambientCochain, map_mul (Φ.Ad t), map_mul (Φ.Ad t), map_mul (Φ.Ad t),
    Ad_cancel, Ad_tT, mul_assoc _ (Φ.tT (w σ)), ← hv, ← mul_assoc]
  constructor
  · exact fun he => ⟨_, _, Ad_spec _ _, ht, he⟩
  · rintro ⟨y, v, hy, hv', he⟩
    rwa [← Ad_eq hy, Φ.LA_unique hv' ht] at he

/-- The original solution in reversed factor order. -/
theorem ambientCochain_old (hw : A.AmbientEquation w) (σ : Γ) :
    Φ.Ad A.t⁻¹ A.X * Φ.dCG (A.U σ) =
      Φ.ambientCochain A.t A.k w σ * Φ.aCG σ (Φ.Ad A.t⁻¹ A.X) := by
  apply (A.ambientCochain_iff (A.compatible_old hw) _ σ).mpr
  rw [Ad_cancel]
  exact hw σ

/-- The point in the new coordinates has the prescribed discrepancy. -/
theorem discrepancy_of_ambientCochain (h : A.Compatible t s w) {E : Φ.CG} (σ : Γ)
    (he : E * Φ.dCG (A.U σ) = Φ.ambientCochain t k w σ * Φ.aCG σ E) :
    Φ.discrepancy (Φ.tH t * Φ.π E) σ =
      Φ.cP (A.b σ) * Φ.ι (k σ) * Φ.tH (Φ.sT (s σ)) := by
  have ht := h σ
  rw [map_mul, map_mul, map_inv, Φ.tH_rr, Φ.tH_act] at ht
  have hz := central_ZA (Φ.ZG_cP _ (A.central σ))
  have htw : Φ.tH t * Φ.π (Φ.tT (w σ)) = Φ.π (Φ.tT (w σ)) * Φ.tH t := by
    rw [← Φ.tH_rr, tH_comm]
  rw [discrepancy, A.twist_eq σ, map_mul Φ.cP, ← Φ.π_dCG, map_mul (Φ.aH σ), ← Φ.π_act,
    mul_inv_rev, ← mul_assoc _ (Φ.π (Φ.dCG (A.U σ))), mul_assoc (Φ.tH t) (Φ.π E),
    ← map_mul Φ.π, he, map_mul Φ.π, mul_assoc _ (Φ.cP (A.z σ)), hz]
  rw [ambientCochain, map_mul Φ.π, π_Ad, Φ.π_lift, map_inv, inv_inv]
  calc
    _ = Φ.ι (k σ) * (Φ.tH t * Φ.π (Φ.tT (w σ)) * (Φ.aH σ (Φ.tH t))⁻¹) * Φ.cP (A.z σ) := by
      group
    _ = _ := by
      rw [htw, ht, mul_assoc, inv_mul_cancel_right, ← mul_assoc,
        ← (commute_ZS (Φ.ZJ_cP _ (A.centerJ σ)) (k σ)).eq]

end Fact

/-- Difference of two cochains with the same right defect, written in the
coordinates of the initial solution. -/
def twistedDifference (E : Φ.CG) (m n : Γ → Φ.CG) (σ : Γ) : Φ.CG :=
  E⁻¹ * m σ * (n σ)⁻¹ * E

private theorem difference_mul_aux {G : Type*} [Group G]
    (E F U m m' m'' n n' n'' z : G) (hU : E * U = n * F)
    (hm : m * m' = m'' * z) (hn : n * n' = n'' * z) :
    E⁻¹ * m'' * n''⁻¹ * E =
      E⁻¹ * m * n⁻¹ * E * (U * (F⁻¹ * m' * n'⁻¹ * F) * U⁻¹) := by
  rw [show m'' = m * m' * z⁻¹ by rw [hm, mul_inv_cancel_right],
    show n'' = n * n' * z⁻¹ by rw [hn, mul_inv_cancel_right],
    show U = E⁻¹ * (n * F) by rw [← hU, inv_mul_cancel_left]]
  group

theorem twistedDifference_mul {E : Φ.CG} {U m n : Γ → Φ.CG}
    (hU : ∀ σ, E * U σ = n σ * Φ.aCG σ E)
    (hd : ∀ σ τ, ∃ z, m σ * Φ.aCG σ (m τ) = m (σ * τ) * z ∧
      n σ * Φ.aCG σ (n τ) = n (σ * τ) * z) (σ τ : Γ) :
    twistedDifference (Φ := Φ) E m n (σ * τ) = twistedDifference (Φ := Φ) E m n σ *
      (U σ * Φ.aCG σ (twistedDifference (Φ := Φ) E m n τ) * (U σ)⁻¹) := by
  obtain ⟨z, hm, hn⟩ := hd σ τ
  simp only [twistedDifference, map_mul, map_inv]
  exact difference_mul_aux _ _ _ _ _ _ _ _ _ z (hU σ) hm hn

theorem ambient_of_twistedDifference {E V : Φ.CG} {U m n : Γ → Φ.CG}
    (hU : ∀ σ, E * U σ = n σ * Φ.aCG σ E)
    (hV : ∀ σ, twistedDifference (Φ := Φ) E m n σ =
      V * (U σ * Φ.aCG σ V * (U σ)⁻¹)⁻¹) (σ : Γ) :
    E * V * U σ = m σ * Φ.aCG σ (E * V) := by
  have hm : m σ = E * (V * (U σ * Φ.aCG σ V * (U σ)⁻¹)⁻¹) * E⁻¹ * n σ := by
    rw [← hV σ, twistedDifference]
    group
  rw [hm, map_mul, show n σ = E * U σ * (Φ.aCG σ E)⁻¹ by rw [hU, mul_inv_cancel_right]]
  group

end Langlands.Stabilization.TwistedElliptic.TransporterAlgebra.Frame
