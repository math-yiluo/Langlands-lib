import Langlands.Stabilization.TwistedElliptic.FullLift

/-! # The cohomology class of the central factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusDual

open GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {W : Type*} [Group W] [TopologicalSpace W]
  (p : W →* Gal F) {R U V : CommGroupScheme (Spec (CommRingCat.of F))}
  (f : R.toGrp ⟶ U.toGrp) (g : U.toGrp ⟶ V.toGrp)

/-- Restrict a dual cocycle along the identity in degree minus one and `g` in degree zero. -/
def restrictCycle : cycles p (f ≫ g) →* cycles p f where
  toFun z := ⟨(fun w => pull g (z.val.1 w), z.val.2), by
    refine ⟨fun x => z.property.1 (push g x), fun w v => ?_, fun w => ?_⟩
    · have e : z.val.1 (w*v) = z.val.1 w * action V (p w) (z.val.1 v) := z.property.2.1 w v
      change pull g (z.val.1 (w*v)) = pull g (z.val.1 w) * action U (p w) (pull g (z.val.1 v))
      rw [e,map_mul,pull_action]
    · exact (pull_comp f g (z.val.1 w)).symm.trans (z.property.2.2 w)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrictCycle_boundary (z : cycles p (f ≫ g)) (t : Points V)
    (h : z.val = (weilComplex p (f ≫ g)).boundary t) :
    (restrictCycle p f g z).val = (weilComplex p f).boundary (pull g t) := by
  change (fun w => pull g (z.val.1 w), z.val.2) = _
  rw [h]
  refine Prod.ext (funext fun w => ?_) (pull_comp f g t)
  change pull g (t⁻¹ * action V (p w) t) = (pull g t)⁻¹ * action U (p w) (pull g t)
  rw [map_mul, map_inv (pull g) t, pull_action]

/-- The homomorphism in continuous degree one induced by restriction. -/
def restrictClass : H1 p (f ≫ g) →* H1 p f :=
  QuotientGroup.lift (boundaries p (f ≫ g)) ((classOf p f).comp (restrictCycle p f g)) (by
    intro z hz
    have he : classOf p (f ≫ g) z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    obtain ⟨t,ht⟩ := (classOf_eq_one p (f ≫ g) z).mp he
    exact (classOf_eq_one p f _).mpr ⟨pull g t,restrictCycle_boundary p f g z t ht⟩)

theorem restrictClass_mk (z : cycles p (f ≫ g)) :
    restrictClass p f g (classOf p (f ≫ g) z) = classOf p f (restrictCycle p f g z) := rfl

variable {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- The restriction to the dual of the ambient two-term complex. -/
def ambientClass : H1 p (T.R.r ≫ T.R.v) →* H1 p T.R.r := restrictClass p T.R.r T.R.v

namespace FullLift

variable [NumberField F] {p T} {z z' : cycles p (T.R.r ≫ T.R.v)}
  (M : FullLift p T z) (N : FullLift p T z') (hp : Continuous p)

/-- The central cocycle as a total cocycle with trivial vertex. -/
def centralCycle (hp : Continuous p) : cycles p T.R.r :=
  ⟨(M.factor,1), fun x => M.continuous_factor hp x, M.factor_cocycle, fun w => by
    change pull T.R.r (M.factor w) = (1 : Points T.R.Tsc)⁻¹ * action T.R.Tsc (p w) 1
    rw [M.central, map_one, inv_one (G := Points T.R.Tsc), one_mul (1 : Points T.R.Tsc)]⟩

private theorem cancel_factor {G : Type*} [CommGroup G] (d a u : G) :
    u * (d * a⁻¹ * u⁻¹) = (d⁻¹)⁻¹ * a⁻¹ := by
  rw [inv_inv, mul_comm u, mul_assoc, inv_mul_cancel, mul_one]

theorem central_boundary :
    (restrictCycle p T.R.r T.R.v z * M.centralCycle hp).val =
      (weilComplex p T.R.r).boundary M.d⁻¹ := by
  refine Prod.ext (funext fun w => ?_) ?_
  · change pull T.R.v (z.val.1 w) * M.factor w = (M.d⁻¹)⁻¹ * action T.R.T (p w) M.d⁻¹
    rw [map_inv (action T.R.T (p w)) M.d]
    exact cancel_factor M.d (action T.R.T (p w) M.d) (pull T.R.v (z.val.1 w))
  · change z.val.2 * 1 = pull T.R.r M.d⁻¹
    rw [mul_one z.val.2, map_inv (pull T.R.r) M.d, M.vertex, inv_inv z.val.2]

include hp in
theorem ambientClass_eq :
    (ambientClass p T (classOf p (T.R.r ≫ T.R.v) z))⁻¹ = classOf p T.R.r (M.centralCycle hp) := by
  have he := (classOf_eq_one p T.R.r _).mpr ⟨M.d⁻¹,M.central_boundary hp⟩
  rw [map_mul] at he
  exact inv_eq_of_mul_eq_one_right he

private theorem central_change {G : Type*} [CommGroup G] (a b t u : G) :
    a * b⁻¹ = t⁻¹ * u ↔ b = a * (t * u⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul, mul_comm (t⁻¹ * u) b, ← mul_inv_eq_iff_eq_mul, mul_inv_rev, inv_inv,
    mul_comm u⁻¹ t, eq_comm]

include hp in
theorem ambientClass_eq_iff :
    ambientClass p T (classOf p (T.R.r ≫ T.R.v) z) = ambientClass p T (classOf p (T.R.r ≫ T.R.v) z') ↔
    ∃ t, pull T.R.r t = 1 ∧ ∀ w, N.factor w = M.factor w * (t * (action T.R.T (p w) t)⁻¹) := by
  rw [← inv_inj, M.ambientClass_eq hp, N.ambientClass_eq hp, ← mul_inv_eq_one, ← map_inv, ← map_mul,
    classOf_eq_one]
  constructor
  · rintro ⟨t,ht⟩
    have he : (1 : Points T.R.Tsc) * 1⁻¹ = pull T.R.r t := congrArg Prod.snd ht
    rw [inv_one (G := Points T.R.Tsc),one_mul (1 : Points T.R.Tsc)] at he
    exact ⟨t,he.symm, fun w => (central_change (M.factor w) (N.factor w) t
      (action T.R.T (p w) t)).mp (congrFun (congrArg Prod.fst ht) w)⟩
  · rintro ⟨t,ht,hw⟩
    refine ⟨t,Prod.ext (funext fun w => ?_) ?_⟩
    · exact (central_change (M.factor w) (N.factor w) t (action T.R.T (p w) t)).mpr (hw w)
    · change (1 : Points T.R.Tsc) * 1⁻¹ = pull T.R.r t
      rw [ht,inv_one (G := Points T.R.Tsc),one_mul (1 : Points T.R.Tsc)]

include hp in
theorem factor_change (he : classOf p (T.R.r ≫ T.R.v) z = classOf p (T.R.r ≫ T.R.v) z') :
    ∃ t, pull T.R.r t = 1 ∧ ∀ w, N.factor w = M.factor w * (t * (action T.R.T (p w) t)⁻¹) :=
  (M.ambientClass_eq_iff N hp).mp (congrArg (ambientClass p T) he)

end FullLift
end Langlands.Stabilization.TwistedElliptic.TorusDual
