import Langlands.Stabilization.TwistedElliptic.GeometricCommutatorLift
import Langlands.Stabilization.TwistedElliptic.EndoscopicDisplacement

/-! # Changing the representative in the simply connected cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution GaloisH1 GeometricEvaluation

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace Adelic

/-- Changing an acting point by the image of `k` conjugates its lifted action by `k`. -/
theorem liftedConjugation_adjust {C H : GroupScheme (Spec (CommRingCat.of F))}
    {p : C ⟶ H} {x y k : WidePoints C} {a b : WidePoints H} (he : wideMap p k * a = b)
    (h : LiftedConjugation p (center H) b x y) :
    LiftedConjugation p (center H) a x (k⁻¹ * y * k) := by
  obtain ⟨U, f, v, hf, hs, hl, hz, hy⟩ := h
  refine ⟨U, f, (f ≫ k)⁻¹ * v, hf, hs, hl, ?_, ?_⟩
  · let u := (f ≫ k) ≫ p.hom.hom
    have e : f ≫ b = u * (f ≫ a) := by rw [← he, MonObj.comp_mul]; rfl
    have hc := commute_of_mem_center hz u
    have eh : (f ≫ a) * (((f ≫ k)⁻¹ * v) ≫ p.hom.hom)⁻¹ =
        (f ≫ b) * (v ≫ p.hom.hom)⁻¹ := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      change _ * (u⁻¹ * _)⁻¹ = _
      calc
        _ = u⁻¹ * ((f ≫ b) * (v ≫ p.hom.hom)⁻¹) * u := by rw [e]; group
        _ = _ := by rw [mul_assoc, hc.eq, inv_mul_cancel_left]
    rw [eh]
    exact hz
  · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, hy]
    group

end Adelic

namespace GeometricEvaluation.CommutatorLift

variable {G C : GroupScheme (Spec (CommRingCat.of F))} {p : C ⟶ G} (m : CommutatorLift p)

omit [NumberField F] in
theorem geom_proj (x y : Geom G) : onPoints p (m.geom x y) * y = x * y * x⁻¹ := by
  change ((lift x y ≫ m.m) ≫ p.hom.hom) * y = _
  rw [m.proj, inv_mul_cancel_right]

omit [NumberField F] in
theorem geom_unit (x : Geom G) : m.geom x 1 = 1 := m.unit x

end GeometricEvaluation.CommutatorLift

namespace PreIndex.Lift

variable {I J : PreIndex L} {w : I.TorusMap J} (l : I.Lift J w)

local notation "T₁" => I.T.R.T.toGrp
local notation "S₁" => I.T.R.Tsc.toGrp
local notation "p₁" => I.T.R.πG ≫ I.T.R.dG

variable (m : CommutatorLift (I.T.R.πG ≫ I.T.R.dG))

/-- Correction to the covering representative when the ambient torus is conjugated by `x`. -/
def adjust (t : WidePoints T₁) : WidePoints I.T.R.CG := m.wide l.x (wideMap I.T.R.t t)

omit [NumberField F] in
private theorem proj_adjust (t : Geom T₁) :
    onPoints (p₁) (m.geom l.x (onPoints I.T.R.t t)) * onPoints I.T.R.t t =
      onPoints J.T.R.t (geomIso l.t t) := by
  rw [m.geom_proj]
  exact (l.ambient t).symm

theorem wide_adjust (t : WidePoints T₁) :
    wideMap (p₁) (l.adjust m t) * wideMap I.T.R.t t = wideMap J.T.R.t (atWide l.t.hom t) :=
  (((Represents.base (p₁)).comp ((m.rep l.x).comp (.base I.T.R.t))).mul
    (.base I.T.R.t)).wide_eq ((Represents.base J.T.R.t).comp (.iso l.t)) I.T.R.maxT.1
    L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure (l.proj_adjust m) t

namespace Correction

variable {l} (q : l.Correction) {e : J.T.R.CG ⟶ I.T.R.CG} (he : e ≫ I.T.R.πG ≫ I.T.R.dG = J.T.R.πG ≫ J.T.R.dG)

omit [NumberField F] in
private theorem target_product (σ : Gal F) (z : Geom S₁) (t : Geom T₁) :
    onPoints J.T.R.r (geomIso l.b z * q.d σ (onPoints I.T.R.r z * t)) * geomIso l.t t =
      σ • geomIso l.t (σ⁻¹ • (onPoints I.T.R.r z * t)) := by
  rw [map_mul, l.cover, q.d_proj, mul_comm (geomIso l.t _), mul_assoc, ← map_mul,
    div_mul_cancel]

omit [NumberField F] in
private theorem twisted_adjust (σ : Gal F) (s : Geom T₁) :
    onPoints J.T.R.t (σ • geomIso l.t (σ⁻¹ • s)) =
      onPoints (p₁) (m.geom (σ • l.x) (onPoints I.T.R.t s)) * onPoints I.T.R.t s := by
  have h : onPoints J.T.R.t (geomIso l.t (σ⁻¹ • s)) =
      l.x * onPoints I.T.R.t (σ⁻¹ • s) * l.x⁻¹ := l.ambient _
  rw [onPoints_smul, h, smul_mul', smul_mul', smul_inv', ← onPoints_smul, smul_inv_smul]
  rw [m.geom_proj]

include he in
omit [NumberField F] in
private theorem cover_proj (σ : Gal F) (z : Geom S₁) (t : Geom T₁) :
    onPoints (p₁) (onPoints (J.T.R.tsc ≫ e)
      (geomIso l.b z * q.d σ (onPoints I.T.R.r z * t)) *
        m.geom l.x (onPoints I.T.R.t t)) =
    onPoints (p₁) (m.geom (σ • l.x) (onPoints I.T.R.t (onPoints I.T.R.r z * t)) *
      onPoints I.T.R.tsc z) := by
  apply mul_right_cancel (b := onPoints I.T.R.t t)
  rw [map_mul, map_mul (onPoints (p₁)), mul_assoc, l.proj_adjust m,
    onPoints_comp_apply, Category.assoc, he, ← J.T.R.r_spec, ← onPoints_comp_apply,
    ← map_mul, q.target_product, twisted_adjust, mul_assoc, onPoints_comp_apply,
    ← I.T.R.r_spec, ← onPoints_comp_apply I.T.R.r, ← map_mul]

include he in
/-- A single comparison on the product of the two source tori simultaneously handles the
cover square and the correction for a Galois translate. -/
theorem cover_change (σ : Gal F) (z : WidePoints S₁) (t : WidePoints T₁)
    (ht : action T₁ σ t = wideMap I.T.R.r z * t) :
    wideMap (J.T.R.tsc ≫ e) (atWide l.b.hom z * q.dw σ (action T₁ σ t)) * l.adjust m t =
      action I.T.R.CG σ (l.adjust m t) * wideMap I.T.R.tsc z := by
  let a := fst S₁ T₁
  let b := snd S₁ T₁
  have hs := ((Represents.base I.T.R.r).comp (.base a)).mul (.base b)
  have h₁ := ((Represents.base (J.T.R.tsc ≫ e)).comp
    (((Represents.iso l.b).comp (.base a)).mul ((q.represents σ).comp hs))).mul
    ((m.rep l.x).comp ((Represents.base I.T.R.t).comp (.base b)))
  have h₂ := ((m.rep (σ • l.x)).comp ((Represents.base I.T.R.t).comp hs)).mul
    ((Represents.base I.T.R.tsc).comp (.base a))
  have h := (h₁.cancel h₂ (I.T.R.maxTsc.1.tensor I.T.R.maxT.1)
    L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure (p₁)
    (CommutatorLift.finite_cover I.T.R.coverG) (by
      simp only [map_one, d_one, mul_one, m.geom_unit])
    (fun v => q.cover_proj m he σ (onPoints a v) (onPoints b v))).2 (lift z t)
  have hz : wideMap a (lift z t) = z := lift_fst z t
  have htb : wideMap b (lift z t) = t := lift_snd z t
  rw [hz, htb, ← ht, wideMap_action] at h
  unfold adjust
  rw [m.action_wide]
  exact h

end Correction
end PreIndex.Lift
end Langlands.Stabilization.TwistedElliptic
