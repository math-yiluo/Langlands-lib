import Langlands.Stabilization.TwistedElliptic.SpecialAmbientDiscrepancy

/-! # Changing the toral part of an inner abelianization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 Adelic Centralizer InnerAbCore

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q q' : Geom L.group}
  {M : StableModel L q} {N : StableModel L q'} {R : TorusResolution M.i}
  {S : TorusResolution N.i}

namespace InnerLaws

variable (H : S.InnerLaws D)

private theorem inv_conj {a : WidePoints L.group} {P Q : WidePoints S.CG}
    (hp : S.AmbientConj a P Q) : S.AmbientConj a P⁻¹ Q⁻¹ := by
  obtain ⟨U, f, k, hf, hs, hl, hz, he⟩ := hp
  refine ⟨U, f, k, hf, hs, hl, hz, ?_⟩
  rw [GrpObj.comp_inv, he, GrpObj.comp_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

include H

/-- Conjugating the acting point by the image of `P` conjugates the result
by `P Q⁻¹`, where `Q` is the action of the original point on `P`. -/
theorem shift_conj {a : WidePoints L.group} {P Q U Y : WidePoints S.CG}
    (hp : S.AmbientConj a P Q) (hu : S.AmbientConj a U Y) :
    S.AmbientConj (wideMap (S.πG ≫ S.dG) P * a * (wideMap (S.πG ≫ S.dG) P)⁻¹)
      U ((Q * P⁻¹)⁻¹ * Y * (Q * P⁻¹)) := by
  have h₁ := H.conj_cover P⁻¹ U
  rw [map_inv, inv_inv] at h₁
  have h₂ := H.mul_conj _ _ _ _ _ (H.mul_conj _ _ _ _ _ (inv_conj hp) hu) hp
  have h₃ := H.comp_conj _ _ _ _ _ (H.comp_conj _ _ _ _ _ h₁ h₂) (H.conj_cover P _)
  rw [← mul_assoc] at h₃
  convert h₃ using 1
  group

omit H in
private theorem shift_identity {K : Type*} [Group K] {W P Q sP sQ d : K}
    (h : W * Q * W⁻¹ = sQ * (sP⁻¹ * d * P)) :
    (sQ * sP⁻¹) * (d * (P * W * P⁻¹)) = W * (Q * P⁻¹) := by
  calc
    _ = sQ * (sP⁻¹ * d * P) * W * P⁻¹ := by group
    _ = _ := by rw [← h]; group

theorem shift_cocycle {a : WidePoints L.group} {P Q W d : WidePoints S.CG} (σ : Gal F)
    (hp : S.AmbientConj a P Q)
    (ha : action L.group σ a = wideMap (S.πG ≫ S.dG) W * a)
    (hd : S.AmbientConj (action L.group σ a) ((action S.CG σ P)⁻¹ * P)
      ((action S.CG σ P)⁻¹ * d * P)) :
    action S.CG σ (Q * P⁻¹) * (d * (P * W * P⁻¹)) = W * (Q * P⁻¹) := by
  have h₁ := H.comp_conj _ _ _ _ _ hp (H.conj_cover W Q)
  rw [← ha] at h₁
  have h₂ := H.mul_conj _ _ _ _ _ (H.galois_conj σ _ _ _ hp) hd
  rw [mul_inv_cancel_left] at h₂
  rw [map_mul, map_inv]
  exact shift_identity (H.unique_conj _ _ _ _ h₁ h₂)

end InnerLaws

namespace Alignment

variable {e : Geom L.group → Geom L.group} {A : R.Alignment S e} (B : A.Correction)
  {p : Geom S.CG}
  (hp : ∀ x, onPoints S.t (geomIso A.t x) =
    onPoints (S.πG ≫ S.dG) p * onPoints R.t x * (onPoints (S.πG ≫ S.dG) p)⁻¹)
  {c : R.CG ⟶ S.CG} (hc : c ≫ S.πG ≫ S.dG = R.πG ≫ R.dG)
  {Q : WidePoints S.CG} {t : WidePoints R.T.toGrp}
  (hQ : S.AmbientConj (wideMap R.t t) (diagonal S.CG p) Q)

include hp hc hQ

/-- The change of the simply connected component absorbs the conjugation of `t`. -/
theorem shift_factor (H : S.InnerLaws D) (X : WidePoints R.CG) :
    wideMap (R.πG ≫ R.dG) X * wideMap R.t t =
      wideMap (S.πG ≫ S.dG) (wideMap c X * (Q * (diagonal S.CG p)⁻¹)) *
        wideMap S.t (atWide A.t.hom t) := by
  rw [map_mul, map_mul, map_inv, H.proj_conj _ _ _ hQ, InnerAbCore.wideMap_diagonal,
    ← wideMap_comp c, hc, A.lifted_torus hp]
  group

include B in
theorem shift_equation (H : S.InnerLaws D) (σ : Gal F)
    (w : WidePoints R.Tsc.toGrp) (hw : action R.T.toGrp σ t = wideMap R.r w * t) :
    action S.CG σ (Q * (diagonal S.CG p)⁻¹) *
        wideMap S.tsc (atWide A.b.hom w * atWide (B.delta σ) (action R.T.toGrp σ t)) =
      wideMap c (wideMap R.tsc w) * (Q * (diagonal S.CG p)⁻¹) := by
  have ha : action L.group σ (wideMap R.t t) =
      wideMap (S.πG ≫ S.dG) (wideMap c (wideMap R.tsc w)) * wideMap R.t t := by
    rw [← wideMap_action, hw, map_mul, wideMap_t_r, ← wideMap_comp c, hc]
  have hd := B.lifted_delta hp σ (action R.T.toGrp σ t)
  rw [wideMap_action, ← action_diagonal'] at hd
  rw [mul_comm (atWide A.b.hom w), map_mul (wideMap S.tsc), A.lifted_cover_torus hp hc]
  exact H.shift_cocycle σ hQ ha hd

include B in
theorem shift_lift (H : S.InnerLaws D) (σ : Gal F)
    (w : WidePoints R.Tsc.toGrp) (hw : action R.T.toGrp σ t = wideMap R.r w * t)
    (X : WidePoints R.CG) (U : Geom R.CG) (Y : WidePoints R.CG)
    (hY : R.AmbientConj (wideMap R.t t) (diagonal R.CG U) Y)
    (he : X * Y = diagonal R.CG U * action R.CG σ X * wideMap R.tsc w) :
    let X' := wideMap c X * (Q * (diagonal S.CG p)⁻¹)
    let U' := diagonal S.CG (onPoints c U)
    ∃ Y', S.AmbientConj (wideMap S.t (atWide A.t.hom t)) U' Y' ∧
      X' * Y' = U' * action S.CG σ X' *
        wideMap S.tsc (atWide A.b.hom w * atWide (B.delta σ) (action R.T.toGrp σ t)) := by
  have h₁ := H.shift_conj hQ (LiftedConjugation.map_cover hc hY)
  rw [InnerAbCore.wideMap_diagonal, InnerAbCore.wideMap_diagonal, ← A.lifted_torus hp] at h₁
  refine ⟨_, h₁, ?_⟩
  have h₂ := congrArg (wideMap c) he
  rw [map_mul, map_mul, map_mul, InnerAbCore.wideMap_diagonal, wideMap_action] at h₂
  rw [map_mul (action S.CG σ), ← mul_assoc (diagonal S.CG _)
    (action S.CG σ (wideMap c X)), mul_assoc (_ * action S.CG σ (wideMap c X)),
    shift_equation B hp hc hQ H σ w hw,
    ← mul_assoc (_ * action S.CG σ (wideMap c X)), ← h₂]
  group

end Alignment
end Langlands.Stabilization.TwistedElliptic.TorusResolution
