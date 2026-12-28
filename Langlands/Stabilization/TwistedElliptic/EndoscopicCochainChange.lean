import Langlands.Stabilization.TwistedElliptic.EndoscopicDisplacement
import Langlands.Stabilization.TwistedElliptic.EndoscopicEdgeCycles
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof

/-! # Pulling an ambient cocycle back through an endoscopic comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.PreIndex.Lift.Correction

open GroupScheme Adelic TorusResolution GeometricEvaluation EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {I J : PreIndex L} {w : I.TorusMap J} {l : I.Lift J w} (q : l.Correction)

local notation "T₁" => I.T.R.T.toGrp
local notation "S₁" => I.T.R.Tsc.toGrp
local notation "T₂" => J.T.R.T.toGrp
local notation "S₂" => J.T.R.Tsc.toGrp
local notation "j₂" => J.P.i ≫ J.T.j

theorem dw_mul (σ : Gal F) (a b : WidePoints T₁) :
    q.dw σ (a * b) = q.dw σ a * q.dw σ b := by
  simp only [dw, wideHom_mul, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem lc_z (t : WidePoints T₁) :
    IsLocallyConstant fun σ => atWide (q.Z σ) (action T₁ σ t) :=
  (q.lcZ.prodMk (AdelicCoefficient.isLocallyConstant_points _ I.T.R.maxT.1 t)).comp
    (fun p => atWide p.1 p.2)

theorem lc_dw (t : WidePoints T₁) : IsLocallyConstant fun σ => q.dw σ (action T₁ σ t) :=
  ((q.lc_z t).comp (wideMap (j₂))).mul
    ((q.lcV.prodMk (AdelicCoefficient.isLocallyConstant_points _ I.T.R.maxT.1 t)).comp
      (fun p => atWide p.1 (wideMap I.T.R.v p.2)))

variable {t : WidePoints I.T.R.T.toGrp} {a : Gal F → WidePoints I.T.R.Tsc.toGrp}
  {b : Gal F → WidePoints J.T.R.Tsc.toGrp}

theorem pull_last (hb : ∀ σ, action T₂ σ (atWide l.t.hom t) =
      wideMap J.T.R.r (b σ) * atWide l.t.hom t)
    (ha : ∀ σ, b σ = atWide l.b.hom (a σ) * q.dw σ (action T₁ σ t)) (σ : Gal F) :
    action T₁ σ t = wideMap I.T.R.r (a σ) * t := by
  have he := q.dw_proj σ t
  rw [hb, ha, map_mul, l.wide_cover, mul_assoc, mul_comm (wideMap J.T.R.r (q.dw σ _)),
    ← mul_assoc] at he
  apply wideIso_inj l.t
  rw [wideHom_mul]
  have h := congrArg (· * atWide l.t.hom (action T₁ σ t)) he
  rw [div_mul_cancel, mul_comm] at h
  exact mul_right_cancel h

private theorem combine {M : Type*} [CommGroup M] {x y z u v r s : M}
    (h : x * u * v * (y * r) = z * (v * s)) (e : s = u * r) : x * y = z := by
  apply mul_right_cancel (b := v * s)
  rw [← h, e]
  ac_rfl

theorem pull_middle (hb : ∀ σ τ, action S₂ σ (b τ) * b σ = b (σ * τ))
    (ha : ∀ σ, b σ = atWide l.b.hom (a σ) * q.dw σ (action T₁ σ t))
    (ht : ∀ σ, action T₁ σ t = wideMap I.T.R.r (a σ) * t) (σ τ : Gal F) :
    action S₁ σ (a τ) * a σ = a (σ * τ) := by
  apply wideIso_inj l.b
  rw [wideHom_mul]
  have h := hb σ τ
  rw [ha, ha, ha, map_mul, q.dw_cover, (q.d_cocycle σ τ).2, act_mul, act_cancel] at h
  refine combine h ?_
  rw [ht τ, map_mul, q.dw_mul, wideMap_action]

private theorem combine_first {M : Type*} [CommGroup M] {x u y z v : M}
    (h : x * (u * y) / z * v = 1) : x * y / z * (u * v) = 1 := by
  rw [← h]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem pull_first (ht : ∀ σ, action T₁ σ t = wideMap I.T.R.r (a σ) * t) (σ τ : Gal F) :
    action J.P.A.toGrp σ (atWide (q.Z τ) (action T₁ τ t)) * atWide (q.Z σ) (action T₁ σ t) /
      atWide (q.Z (σ * τ)) (action T₁ (σ * τ) t) *
        (atWide (q.Z σ) (wideMap I.T.R.r (action S₁ σ (a τ))) *
          atWide (q.W σ τ) (action I.T.R.V.toGrp (σ * τ) (wideMap I.T.R.v t))) = 1 := by
  have h := q.wide_second σ τ (action T₁ (σ * τ) t)
  have e : atWide (q.Z σ) (action T₁ (σ * τ) t) =
      atWide (q.Z σ) (wideMap I.T.R.r (action S₁ σ (a τ))) * atWide (q.Z σ) (action T₁ σ t) := by
    rw [act_mul, ht τ, map_mul, wideMap_action, wideHom_mul]
  rw [e, wideMap_action I.T.R.v, act_mul (G := T₁), act_cancel] at h
  rw [act_mul (G := T₁)]
  exact combine_first h

theorem pull_cycle (hb : (1, b, atWide l.t.hom t) ∈ J.T.R.ambient.cycles)
    (ha : ∀ σ, b σ = atWide l.b.hom (a σ) * q.dw σ (action T₁ σ t)) :
    (1, a, t) ∈ I.T.R.ambient.cycles := by
  have ht := q.pull_last hb.2.2.2.2 ha
  refine ⟨IsLocallyConstant.one, ?_, fun _ _ _ => Subsingleton.elim (α := PUnit.{u+1}) _ _,
    ?_, ht⟩
  · have e : atWide l.b.hom ∘ a = fun σ => b σ / q.dw σ (action T₁ σ t) := by
      funext σ
      rw [Function.comp_apply, ha, mul_div_cancel_right]
    have hl : IsLocallyConstant b := hb.2.1
    exact IsLocallyConstant.desc a (atWide l.b.hom) (e.symm ▸ hl.div (q.lc_dw t))
      (wideIso_inj l.b)
  · intro σ τ
    change action S₁ σ (a τ) * a σ = 1 * a (σ * τ)
    rw [one_mul]
    apply q.pull_middle _ ha ht
    intro s r
    have h := hb.2.2.2.1 s r
    change action S₂ s (b r) * b s = 1 * b (s * r) at h
    rwa [one_mul] at h

/-- The pre-endoscopic edge is carried to the edge of the original cycle. -/
theorem pull_edge (φ : (preClasses I.P).Transport (preClasses J.P)) (hφ : l.Induces q φ)
    (hb : (1, b, atWide l.t.hom t) ∈ J.T.R.ambient.cycles)
    (ha : ∀ σ, b σ = atWide l.b.hom (a σ) * q.dw σ (action T₁ σ t)) :
    φ.onH0 (I.edge (I.T.R.ambient.classOf ⟨(1, a, t), q.pull_cycle hb ha⟩)) =
      J.edge (J.T.R.ambient.classOf ⟨(1, b, atWide l.t.hom t), hb⟩) := by
  refine I.edge_transport_of_cochains J q φ hφ _ _ ⟨_, q.lc_z t⟩ (l.wide_quotient t).symm
    (fun σ => ?_) (q.pull_first (q.pull_last hb.2.2.2.2 ha))
  change wideMap (j₂) (atWide (q.Z σ) (action T₁ σ t)) *
    (atWide l.b.hom (a σ) * atWide (q.V σ) (action I.T.R.V.toGrp σ (wideMap I.T.R.v t))) = b σ
  rw [ha, dw, wideMap_action, mul_left_comm]

end Langlands.Stabilization.TwistedElliptic.PreIndex.Lift.Correction
