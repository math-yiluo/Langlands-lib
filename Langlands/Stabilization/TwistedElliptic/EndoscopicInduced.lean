import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicDisplacement
import Langlands.Stabilization.TwistedElliptic.TorusResolutionExact
import Langlands.Stabilization.TwistedElliptic.InnerAction

/-! # Cochain transport of pre-endoscopic adelic classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution GaloisH1 GeometricEvaluation EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]

/-- Evaluation of a geometric homomorphism descends modulo diagonal points. -/
def Adelic.geometricClassMap {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (h : overClosure T.toGrp ⟶ overClosure U.toGrp) : Classes T →* Classes U :=
  QuotientGroup.map _ _ (wideTransport h) (by
    rintro _ ⟨x, rfl⟩
    exact atWide_diagonal_mem h x)

namespace PreIndex.Lift

variable {L : QuasiSplitChart F} {I J : PreIndex L} {w : I.TorusMap J} (l : I.Lift J w)

local notation "A₁" => I.P.A.toGrp
local notation "A₂" => J.P.A.toGrp
local notation "S₁" => I.T.R.Tsc.toGrp
local notation "S₂" => J.T.R.Tsc.toGrp
local notation "C₁" => I.T.R.V.toGrp
local notation "C₂" => J.T.R.V.toGrp
local notation "f₁" => I.P.i ≫ I.T.j
local notation "f₂" => J.P.i ≫ J.T.j
local notation "g₁" => I.T.R.r ≫ I.T.R.v
local notation "g₂" => J.T.R.r ≫ J.T.R.v

theorem wide_pre (x : WidePoints A₁) :
    wideMap (f₂) (atWide l.a.hom x) = atWide l.b.hom (wideMap (f₁) x) :=
  ((Represents.base (f₂)).comp (.iso l.a)).wide_eq
    ((Represents.iso l.b).comp (.base (f₁))) I.P.torus (torus_geom J.T.R.maxTsc.1) l.pre x

theorem wide_last (x : WidePoints S₁) :
    wideMap (g₂) (atWide l.b.hom x) = atWide l.c.hom (wideMap (g₁) x) := by
  rw [← wideMap_comp_apply, l.wide_cover, l.wide_quotient, wideMap_comp_apply]

namespace Correction

variable {l} (q : l.Correction)

omit [NumberField F] in
private theorem pre_complex (K : PreIndex L) (x : Geom K.P.A.toGrp) :
    onPoints K.T.R.v (onPoints K.T.R.r (onPoints (K.P.i ≫ K.T.j) x)) = 1 := by
  rw [onPoints_comp_apply K.T.R.r, onPoints_comp_apply]
  exact (preComplex K.P).complex _ x

/-- Compare after both finite-kernel maps, then cancel them on pointed morphisms. -/
theorem wide_actA (σ : Gal F) (x : WidePoints A₁) :
    action A₂ σ (atWide l.a.hom x) = atWide l.a.hom (action A₁ σ x) *
      atWide (q.Z σ) (wideMap I.T.R.r (action S₁ σ (wideMap (f₁) x))) := by
  have h := Represents.conj σ l.a.hom
  have k := (Represents.iso l.a).mul ((Represents.hom (q.Z σ)).comp
    ((Represents.base I.T.R.r).comp (.base (f₁))))
  have he := h.cancel k I.P.torus (torus_geom J.T.R.maxTsc.1) (f₂) (finite_pre J)
    (by simp) (by
      refine (((Represents.base (f₂)).comp h).cancel ((Represents.base (f₂)).comp k)
        I.P.torus (torus_geom J.T.R.maxT.1) J.T.R.r (finite_r J) (by simp) ?_).1
      intro y
      change onPoints J.T.R.r (onPoints (f₂) (σ • geomIso l.a (σ⁻¹ • y))) = _
      have hd := q.d_proj σ (onPoints I.T.R.r (onPoints (f₁) y))
      rw [d, pre_complex, geom_one, mul_one] at hd
      rw [onPoints_smul, onPoints_smul, l.pre, l.cover, onPoints_smul, onPoints_smul,
        map_mul, l.pre, map_mul, l.cover, hd, mul_comm, div_mul_cancel])
  have hx := he.2 (action A₁ σ x)
  rw [act_cancel, wideMap_action (f₁)] at hx
  exact hx

/-- Lift the input on geometric points, then compare on the quotient torus. -/
theorem wide_actC (σ : Gal F) (z : WidePoints C₁) :
    action C₂ σ (atWide l.c.hom z) = atWide l.c.hom (action C₁ σ z) *
      wideMap (g₂) (atWide (q.V σ) (action C₁ σ z)) := by
  have h := (Represents.conj σ l.c.hom).wide_eq
    ((Represents.iso l.c).mul ((Represents.base (g₂)).comp (.hom (q.V σ))))
    I.T.R.torusV (torus_geom J.T.R.torusV) (by
      intro y
      obtain ⟨t, ht⟩ := (I.T.R.geometricExact (AlgebraicClosure F)).1 y
      change onPoints I.T.R.v t = y at ht
      change σ • geomIso l.c (σ⁻¹ • y) = _
      have hd := congrArg (onPoints J.T.R.v) (q.d_proj σ t)
      rw [d, map_mul, map_mul, pre_complex, one_mul, map_div, onPoints_smul,
        l.quotient, l.quotient, onPoints_smul, ht, onPoints_comp_apply J.T.R.r] at hd
      exact div_eq_iff_eq_mul'.mp hd.symm) (action C₁ σ z)
  rw [act_cancel] at h
  exact h

theorem wide_actB (σ : Gal F) (y : WidePoints S₁) :
    action S₂ σ (atWide l.b.hom y) = atWide l.b.hom (action S₁ σ y) *
      wideMap (f₂) (atWide (q.Z σ) (wideMap I.T.R.r (action S₁ σ y))) *
      atWide (q.V σ) (action C₁ σ (wideMap (g₁) y)) := by
  rw [q.dw_cover, dw, wideMap_comp_apply, wideMap_action (g₁), mul_assoc]

private theorem isolate {M : Type*} [CommGroup M] {a b c d : M}
    (h : a * b / c * d = 1) : a = c / (d * b) := by
  rw [div_mul_eq_mul_div, div_eq_one] at h
  rw [eq_div_iff_mul_eq', ← h, mul_comm d, mul_assoc]

theorem wide_actU (σ τ : Gal F) (y : WidePoints S₁) :
    action A₂ σ (atWide (q.Z τ) (wideMap I.T.R.r (action S₁ τ y))) =
      atWide (q.Z (σ * τ)) (wideMap I.T.R.r (action S₁ (σ * τ) y)) /
        (atWide (q.W σ τ) (action C₁ (σ * τ) (wideMap (g₁) y)) *
          atWide (q.Z σ) (wideMap I.T.R.r (action S₁ σ (action S₁ τ y)))) := by
  have h := q.wide_second σ τ (action I.T.R.T.toGrp σ (wideMap I.T.R.r (action S₁ τ y)))
  rw [act_cancel, ← wideMap_action I.T.R.r, ← act_mul, wideMap_comp_apply,
    wideMap_action (g₁)] at h
  rw [← act_mul]
  exact isolate h

omit [NumberField F] in
private theorem boundary (σ τ : Gal F) (x : Geom C₁) :
    onPoints (f₂) (atGeom (q.W σ τ) x) =
      σ • atGeom (q.V τ) (σ⁻¹ • x) * atGeom (q.V σ) x / atGeom (q.V (σ * τ)) x := by
  have h := q.second σ τ ((σ * τ)⁻¹ • x)
  rwa [smul_inv_smul, mul_inv_rev, mul_smul, smul_inv_smul] at h

theorem wide_actV (σ τ : Gal F) (z : WidePoints C₁) :
    action S₂ σ (atWide (q.V τ) (action C₁ τ z)) =
      wideMap (f₂) (atWide (q.W σ τ) (action C₁ (σ * τ) z)) *
        atWide (q.V (σ * τ)) (action C₁ (σ * τ) z) /
          atWide (q.V σ) (action C₁ σ (action C₁ τ z)) := by
  have h := (Represents.conj σ (q.V τ)).wide_eq
    ((((Represents.base (f₂)).comp (.hom (q.W σ τ))).mul (.hom (q.V (σ * τ)))).div
      (.hom (q.V σ))) I.T.R.torusV (torus_geom J.T.R.maxTsc.1)
    (fun x => by rw [q.boundary, div_mul_cancel, mul_div_cancel_right]) (action C₁ (σ * τ) z)
  rw [act_mul, act_cancel] at h
  rw [act_mul]
  exact h

private theorem boundary_boundary {M : Type*} [CommGroup M] (a b c d e f : M) :
    a * b / c = (a * d / e) * (b * f / d) / (c * f / e) := by
  rw [eq_div_iff_mul_eq', div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- The third identity follows by expanding the boundary of `V` and cancelling `f₂`. -/
theorem wide_actW (σ τ υ : Gal F) (z : WidePoints C₁) :
    action A₂ σ (atWide (q.W τ υ) (action C₁ (τ * υ) z)) =
      atWide (q.W (σ * τ) υ) (action C₁ (σ * τ * υ) z) *
        atWide (q.W σ τ) (action C₁ (σ * τ) (action C₁ υ z)) /
          atWide (q.W σ (τ * υ)) (action C₁ (σ * (τ * υ)) z) := by
  have h := (Represents.conj σ (q.W τ υ)).cancel
    (((Represents.hom (q.W (σ * τ) υ)).mul (.hom (q.W σ τ))).div (.hom (q.W σ (τ * υ))))
    I.T.R.torusV (torus_geom J.T.R.maxTsc.1) (f₂) (finite_pre J) (by simp) (by
      intro x
      rw [onPoints_smul, map_div, map_mul, q.boundary, q.boundary, q.boundary, q.boundary,
        smul_div', smul_mul', mul_inv_rev, mul_smul, mul_smul, mul_assoc σ τ υ]
      exact boundary_boundary _ _ _ _ _ _) |>.2 (action C₁ (σ * (τ * υ)) z)
  simp only [act_mul, act_cancel] at h ⊢
  exact h

set_option maxHeartbeats 1000000 in
/-- The six geometric maps on representatives satisfy the transport equations on classes. -/
theorem exists_induced : ∃ φ, l.Induces q φ := by
  refine ⟨{
    a := geometricClassMap l.a.hom
    b := geometricClassMap l.b.hom
    c := geometricClassMap l.c.hom
    squareF := ?_
    squareG := ?_
    U := fun σ => (geometricClassMap (q.Z σ)).comp
      ((classMap I.T.R.r).comp (classAction I.T.R.Tsc σ))
    V := fun σ => (geometricClassMap (q.V σ)).comp (classAction I.T.R.V σ)
    W := fun σ τ => (geometricClassMap (q.W σ τ)).comp (classAction I.T.R.V (σ * τ))
    lcU := ?_
    lcV := ?_
    lcW := ?_
    actA := ?_
    actB := ?_
    actC := ?_
    actU := ?_
    actV := ?_
    actW := ?_ }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  · intro x
    change Classes I.P.A at x
    induction x using QuotientGroup.induction_on with
    | _ x => exact congrArg (proj J.T.R.Tsc) (l.wide_pre x).symm
  · intro y
    change Classes I.T.R.Tsc at y
    induction y using QuotientGroup.induction_on with
    | _ y => exact congrArg (proj J.T.R.V) (l.wide_last y).symm
  · intro y
    change Classes I.T.R.Tsc at y
    induction y using QuotientGroup.induction_on with
    | _ y =>
      exact (q.lcZ.prodMk (AdelicCoefficient.isLocallyConstant_points _ I.T.R.maxTsc.1 y)).comp
        fun p => proj J.P.A (atWide p.1 (wideMap I.T.R.r p.2))
  · intro z
    change Classes I.T.R.V at z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      exact (q.lcV.prodMk (AdelicCoefficient.isLocallyConstant_points _ I.T.R.torusV z)).comp
        fun p => proj J.T.R.Tsc (atWide p.1 p.2)
  · intro z
    change Classes I.T.R.V at z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      have h := AdelicCoefficient.isLocallyConstant_points _ I.T.R.torusV z
      exact (q.lcW.prodMk (h.comp_continuous (continuous_fst.mul continuous_snd))).comp
        fun p => proj J.P.A (atWide p.1 p.2)
  · intro σ x
    change Classes I.P.A at x
    induction x using QuotientGroup.induction_on with
    | _ x =>
      have h := congrArg (proj J.P.A) (q.wide_actA σ x)
      rw [map_mul (proj J.P.A)] at h
      exact h
  · intro σ y
    change Classes I.T.R.Tsc at y
    induction y using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj J.T.R.Tsc) (q.wide_actB σ y)
      rw [map_mul (proj J.T.R.Tsc), map_mul (proj J.T.R.Tsc)] at h
      exact h
  · intro σ z
    change Classes I.T.R.V at z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      have h := congrArg (proj J.T.R.V) (q.wide_actC σ z)
      rw [map_mul (proj J.T.R.V)] at h
      exact h
  · intro σ τ y
    change Classes I.T.R.Tsc at y
    induction y using QuotientGroup.induction_on with
    | _ y =>
      have h := congrArg (proj J.P.A) (q.wide_actU σ τ y)
      rw [map_div (proj J.P.A), map_mul (proj J.P.A)] at h
      exact h
  · intro σ τ z
    change Classes I.T.R.V at z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      have h := congrArg (proj J.T.R.Tsc) (q.wide_actV σ τ z)
      rw [map_div (proj J.T.R.Tsc), map_mul (proj J.T.R.Tsc)] at h
      exact h
  · intro σ τ υ z
    change Classes I.T.R.V at z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      have h := congrArg (proj J.P.A) (q.wide_actW σ τ υ z)
      rw [map_div (proj J.P.A), map_mul (proj J.P.A)] at h
      exact h

end Correction
end PreIndex.Lift

/-- A lift with correction induces a cochain transport of pre-endoscopic adelic classes. -/
theorem induced : InducedStatement.{u} := by
  intro F _ _ L I J _ _ w _ l q
  exact q.exists_induced

end Langlands.Stabilization.TwistedElliptic
