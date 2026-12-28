import Langlands.Stabilization.TwistedElliptic.GeometricComparison
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction

/-! # Lifting the displacement and the second homotopy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution GaloisH1 GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

namespace GeometricEvaluation

omit [NumberField F] in
@[simp] theorem geom_one (f : overClosure G ⟶ overClosure H) : atGeom f 1 = 1 := by
  simp only [atGeom, map_one]

theorem wideHom_mul (f : overClosure G ⟶ overClosure H) (a b : WidePoints G) :
    atWide f (a * b) = atWide f a * atWide f b := by
  simp only [atWide, map_mul, MonObj.mul_comp]

theorem wideHom_div (f : overClosure G ⟶ overClosure H) (a b : WidePoints G) :
    atWide f (a / b) = atWide f a / atWide f b := by
  simp only [atWide, div_eq_mul_inv, map_mul, map_inv, MonObj.mul_comp, GrpObj.inv_comp]

theorem wideIso_cancel (f : overClosure G ≅ overClosure H) (x : WidePoints H) :
    atWide f.hom (atWide f.inv x) = x := by
  rw [← atWide_comp, f.inv_hom_id, atWide_id]

theorem wideIso_inj (f : overClosure G ≅ overClosure H) : Function.Injective (atWide f.hom) := by
  intro x y e
  have h := congrArg (atWide f.inv) e
  rwa [← atWide_comp, f.hom_inv_id, atWide_id, ← atWide_comp, f.hom_inv_id, atWide_id] at h

theorem act_mul (σ τ : Gal F) (x : WidePoints G) :
    action G (σ * τ) x = action G σ (action G τ x) := by rw [map_mul]; rfl

@[simp] theorem act_cancel (σ : Gal F) (x : WidePoints G) :
    action G σ⁻¹ (action G σ x) = x := by rw [← act_mul, inv_mul_cancel, map_one]; rfl

end GeometricEvaluation

namespace PreIndex.Lift

variable {L : QuasiSplitChart F} {I J : PreIndex L} {w : I.TorusMap J} (l : I.Lift J w)

local notation "T₁" => I.T.R.T.toGrp
local notation "S₁" => I.T.R.Tsc.toGrp
local notation "T₂" => J.T.R.T.toGrp
local notation "S₂" => J.T.R.Tsc.toGrp
local notation "j₂" => J.P.i ≫ J.T.j

theorem wide_cover (x : WidePoints S₁) :
    wideMap J.T.R.r (atWide l.b.hom x) = atWide l.t.hom (wideMap I.T.R.r x) :=
  ((Represents.base J.T.R.r).comp (.iso l.b)).wide_eq
    ((Represents.iso l.t).comp (.base I.T.R.r)) I.T.R.maxTsc.1 (torus_geom J.T.R.maxT.1) l.cover x

theorem wide_quotient (x : WidePoints T₁) :
    wideMap J.T.R.v (atWide l.t.hom x) = atWide l.c.hom (wideMap I.T.R.v x) :=
  ((Represents.base J.T.R.v).comp (.iso l.t)).wide_eq
    ((Represents.iso l.c).comp (.base I.T.R.v)) I.T.R.maxT.1 (torus_geom J.T.R.torusV) l.quotient x

namespace Correction

variable {l} (q : l.Correction)

/-- The discrepancy as a map on the covering torus, with input already translated. -/
def d (σ : Gal F) (z : Geom T₁) : Geom S₂ :=
  onPoints (j₂) (atGeom (q.Z σ) z) * atGeom (q.V σ) (onPoints I.T.R.v z)

/-- Evaluation of the discrepancy over the geometric adeles. -/
def dw (σ : Gal F) (z : WidePoints T₁) : WidePoints S₂ :=
  wideMap (j₂) (atWide (q.Z σ) z) * atWide (q.V σ) (wideMap I.T.R.v z)

theorem represents (σ : Gal F) : GeometricEvaluation.Represents (q.d σ) (q.dw σ) :=
  ((Represents.base (j₂)).comp (.hom (q.Z σ))).mul
    ((Represents.hom (q.V σ)).comp (.base I.T.R.v))

theorem represents_conj (σ τ : Gal F) :
    GeometricEvaluation.Represents (fun z => σ • q.d τ (σ⁻¹ • z))
      (fun z => action S₂ σ (q.dw τ (action T₁ σ⁻¹ z))) := by
  simpa only [d, dw, smul_mul', onPoints_smul, wideMap_action, map_mul] using
    ((Represents.base (j₂)).comp (.conj σ (q.Z τ))).mul
      ((Represents.conj σ (q.V τ)).comp (.base I.T.R.v))

omit [NumberField F] in
@[simp] theorem d_one (σ : Gal F) : q.d σ 1 = 1 := by simp [d]

omit [NumberField F] in
theorem d_proj (σ : Gal F) (z : Geom T₁) :
    onPoints J.T.R.r (q.d σ z) = σ • geomIso l.t (σ⁻¹ • z) / geomIso l.t z := by
  simpa only [d, smul_inv_smul, ← onPoints_smul] using (q.displacement σ (σ⁻¹ • z)).symm

theorem dw_proj (σ : Gal F) (z : WidePoints T₁) :
    wideMap J.T.R.r (q.dw σ (action T₁ σ z)) =
      action T₂ σ (atWide l.t.hom z) / atWide l.t.hom (action T₁ σ z) := by
  have h := ((Represents.base J.T.R.r).comp (q.represents σ)).wide_eq
    ((Represents.conj σ l.t.hom).div (.iso l.t)) I.T.R.maxT.1 (torus_geom J.T.R.maxT.1)
    (q.d_proj σ) (action T₁ σ z)
  rw [act_cancel] at h
  exact h

/-- The cocycle identity lifts through `r` because it is an identity of pointed morphisms. -/
theorem d_cocycle (σ τ : Gal F) :
    (∀ z, q.d (σ * τ) z = σ • q.d τ (σ⁻¹ • z) * q.d σ z) ∧
    ∀ z, q.dw (σ * τ) z = action S₂ σ (q.dw τ (action T₁ σ⁻¹ z)) * q.dw σ z := by
  apply (q.represents (σ * τ)).cancel ((q.represents_conj σ τ).mul (q.represents σ))
    I.T.R.maxT.1 (torus_geom J.T.R.maxT.1) J.T.R.r (finite_r J)
  · simp
  intro z
  rw [map_mul, onPoints_smul, q.d_proj, q.d_proj, q.d_proj, mul_smul, mul_inv_rev, mul_smul]
  simp only [div_eq_mul_inv, smul_mul', smul_inv']
  group

theorem dw_cover (σ : Gal F) (z : WidePoints S₁) :
    action S₂ σ (atWide l.b.hom z) = atWide l.b.hom (action S₁ σ z) *
      q.dw σ (wideMap I.T.R.r (action S₁ σ z)) := by
  have h := (Represents.conj σ l.b.hom).cancel
    ((Represents.iso l.b).mul ((q.represents σ).comp (.base I.T.R.r))) I.T.R.maxTsc.1
    (torus_geom J.T.R.maxT.1) J.T.R.r (finite_r J) (by simp) (by
      intro x
      change onPoints J.T.R.r (σ • geomIso l.b (σ⁻¹ • x)) = _
      rw [onPoints_smul, l.cover, map_mul, l.cover, q.d_proj, onPoints_smul]
      rw [mul_comm, div_mul_cancel]) |>.2 (action S₁ σ z)
  rw [act_cancel] at h
  exact h

private theorem three_factors {M : Type*} [CommGroup M] {a b c x y z : M}
    (h : c * z = a * x * (b * y)) : a * b / c * (x * y / z) = 1 := by
  rw [div_mul_div_comm, h, mul_mul_mul_comm, div_self']

theorem second_d (σ τ : Gal F) (x : Geom T₁) :
    onPoints (j₂) (σ • atGeom (q.Z τ) (σ⁻¹ • x) * atGeom (q.Z σ) x /
      atGeom (q.Z (σ * τ)) x * atGeom (q.W σ τ) (onPoints I.T.R.v x)) = 1 := by
  have hs := q.second σ τ ((σ * τ)⁻¹ • onPoints I.T.R.v x)
  rw [smul_inv_smul, mul_inv_rev, mul_smul, smul_inv_smul] at hs
  have hd := (q.d_cocycle σ τ).1 x
  unfold d at hd
  rw [smul_mul', onPoints_smul] at hd
  rw [map_mul, map_div, map_mul, onPoints_smul, hs]
  exact three_factors hd

/-- The first-coordinate boundary follows by cancelling through the pre-endoscopic torus map. -/
theorem wide_second (σ τ : Gal F) (x : WidePoints T₁) :
    action J.P.A.toGrp σ (atWide (q.Z τ) (action T₁ σ⁻¹ x)) * atWide (q.Z σ) x /
      atWide (q.Z (σ * τ)) x * atWide (q.W σ τ) (wideMap I.T.R.v x) = 1 := by
  have h := (((Represents.conj σ (q.Z τ)).mul (.hom (q.Z σ))).div
    (.hom (q.Z (σ * τ)))).mul ((Represents.hom (q.W σ τ)).comp (.base I.T.R.v))
  exact (h.cancel .one I.T.R.maxT.1 (torus_geom J.T.R.maxTsc.1) (j₂) (finite_pre J)
    (by simp) (fun z => (q.second_d σ τ z).trans (map_one _).symm)).2 x

end Correction
end PreIndex.Lift
end Langlands.Stabilization.TwistedElliptic
