import Langlands.Stabilization.TwistedElliptic.CriterionOriginal

/-! # The ambient torus equation in the Langlands criterion -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Enlargement

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x : WidePoints P.H}

namespace Factorization

private theorem cancel_ambient {H : Type*} [Group H] {X T U K W r z X' T' : H}
    (hz : ∀ a, Commute z a)
    (hx : X * T * (U * z) * (X' * T')⁻¹ = K * r * z)
    (hw : X * (T * U * T⁻¹) = K * (r * X' * r⁻¹) * W) :
    r = W * T * T'⁻¹ := by
  have h : K * (r * X' * r⁻¹) * W * T * z = K * (r * X' * r⁻¹) * (r * T') * z := by
    calc
      _ = X * T * (U * z) := by rw [← hw]; group
      _ = K * r * z * (X' * T') := mul_inv_eq_iff_eq_mul.mp hx
      _ = _ := by rw [mul_assoc (K * r), (hz _).eq]; group
  have he : W * T = r * T' := by
    rw [mul_assoc (K * _)] at h
    exact mul_left_cancel (mul_right_cancel h)
  rw [he, mul_inv_cancel_right]

variable (A : P.Factorization D x)

/-- Projecting the ambient equation recovers the residual torus point. -/
theorem residual_eq {w : Gal F → WidePoints R.Tsc.toGrp}
    (hw : A.AmbientEquation w) (σ : Gal F) :
    A.residual σ = wideMap P.t (wideMap P.incl (wideMap R.r (w σ)) * A.t *
      (action P.T.toGrp σ A.t)⁻¹) := by
  obtain ⟨y, v, hy, hv, he⟩ := hw σ
  have hp := congrArg (wideMap P.ambientCover) he
  rw [map_mul, map_mul, map_mul, P.project_ambient_conj hy, P.project_ambient_conj hv,
    ← wideMap_comp R.lift, ← wideMap_comp R.tsc] at hp
  have htor : R.tsc ≫ P.ambientCover = R.r ≫ P.incl ≫ P.t := by
    rw [P.incl_spec, ← Category.assoc, R.r_spec, ambientCover, Category.assoc, Category.assoc]
  rw [htor, wideMap_comp R.r, wideMap_comp P.incl] at hp
  have hx : P.discrepancy D x σ =
      wideMap P.stableCover (A.k σ) * A.residual σ * P.constantPoint (A.z σ) := by
    rw [A.discrepancy_eq, residual, mul_assoc (wideMap P.stableCover _),
      inv_mul_cancel_right, (P.commute_stableCover (A.centerJ σ) _).eq, mul_assoc]
  have hu : wideMap P.j (diagonal L.group (D.u σ)) =
      wideMap P.ambientCover (diagonal R.CG (A.U σ)) * P.constantPoint (A.z σ) := by
    rw [A.twist_eq, map_mul, map_mul, ambientCover, ← Category.assoc, wideMap_comp,
      wideMap_diagonal]
    rfl
  conv_lhs at hx =>
    rw [discrepancy, A.point_eq, hu, map_mul (action P.H σ), action_wideMap,
      action_wideMap]
  rw [map_mul, map_mul, map_inv]
  exact cancel_ambient (P.commute_constantPoint (A.central σ)) hx hp

private theorem torus_cancel {H : Type*} [CommGroup H] (w w₀ a t t₀ a' t₀' : H) :
    w * w₀ * (a * (t * t₀)) * (a' * (w * t * t₀'))⁻¹ = a * (w₀ * t₀ * t₀'⁻¹) * a'⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc (a * _), inv_mul_cancel_left,
    mul_assoc a, mul_assoc (w₀ * t₀), mul_comm (w * t), inv_mul_cancel_left]
  ac_rfl

private theorem torus_equation (P : Enlargement M R)
    (a : WidePoints P.S.toGrp) (t : WidePoints R.T.toGrp) (w : WidePoints R.Tsc.toGrp)
    (w₀ : Geom R.Tsc.toGrp) (t₀ : Geom R.T.toGrp) (σ : Gal F)
    (hZ : action R.T.toGrp σ t = wideMap R.r w * t) :
    wideMap P.incl (wideMap R.r (w * diagonal R.Tsc.toGrp w₀)) *
        (wideMap P.s a * wideMap P.incl (t * diagonal R.T.toGrp t₀)) *
        (action P.T.toGrp σ (wideMap P.s a * wideMap P.incl (t * diagonal R.T.toGrp t₀)))⁻¹ =
      wideMap P.s a * wideMap P.incl (diagonal R.T.toGrp
        (GaloisH1.onPoints R.r w₀ * t₀ * (σ • t₀)⁻¹)) *
        (action P.T.toGrp σ (wideMap P.s a))⁻¹ := by
  rw [map_mul (wideMap R.r), wideMap_diagonal, map_mul (action P.T.toGrp σ),
    action_wideMap P.incl, map_mul (action R.T.toGrp σ), hZ, action_diagonal_smul]
  simp only [map_mul, map_inv]
  exact torus_cancel (H := Points P.T (GeomAdeles F)) (wideMap P.incl (wideMap R.r w))
    (wideMap P.incl (diagonal R.T.toGrp (GaloisH1.onPoints R.r w₀))) (wideMap P.s a)
    (wideMap P.incl t) (wideMap P.incl (diagonal R.T.toGrp t₀))
    (action P.T.toGrp σ (wideMap P.s a)) (wideMap P.incl (diagonal R.T.toGrp (σ • t₀)))

/-- Multiplying the normalized ambient defect by the coboundary of the
torus component cancels the whole original ambient cycle. -/
theorem residual_of_correction {Z : R.ambient.cycles}
    {w₀ : Gal F → Geom R.Tsc.toGrp} {a : WidePoints P.S.toGrp} {t₀ : Geom R.T.toGrp}
    (hw : A.AmbientEquation (fun σ => (show WidePoints R.Tsc.toGrp from Z.val.2.1 σ) *
      diagonal R.Tsc.toGrp (w₀ σ)))
    (ht : A.t = wideMap P.s a * wideMap P.incl
      ((show WidePoints R.T.toGrp from Z.val.2.2) * diagonal R.T.toGrp t₀))
    (σ : Gal F) :
    A.residual σ = wideMap P.stableTorus a *
      P.constantPoint (GaloisH1.onPoints R.t
        (GaloisH1.onPoints R.r (w₀ σ) * t₀ * (σ • t₀)⁻¹)) *
      (action P.H σ (wideMap P.stableTorus a))⁻¹ := by
  have hZ : action R.T.toGrp σ Z.val.2.2 = wideMap R.r (Z.val.2.1 σ) *
      (show WidePoints R.T.toGrp from Z.val.2.2) :=
    Z.property.2.2.2.2 σ
  have hdiag (c : Geom R.T.toGrp) :
      P.constantPoint (GaloisH1.onPoints R.t c) =
        wideMap P.t (wideMap P.incl (diagonal R.T.toGrp c)) := by
    rw [← wideMap_comp, P.incl_spec, wideMap_comp, wideMap_diagonal]
    rfl
  rw [A.residual_eq hw, ht, hdiag, stableTorus, wideMap_comp, action_wideMap P.t,
    ← map_mul (wideMap P.t), ← map_inv (wideMap P.t), ← map_mul (wideMap P.t)]
  exact congrArg (wideMap P.t) (torus_equation P a Z.val.2.2 (Z.val.2.1 σ) (w₀ σ) t₀ σ hZ)

end Factorization

end Langlands.Stabilization.TwistedElliptic.Enlargement
