import Langlands.Stabilization.TwistedElliptic.MatrixFactor

/-! # The central cocycle of the marked obstruction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

private theorem commutator_ratio {G : Type*} [Group G] {s t g h x a b d u c : G}
    (hg : s * g * s⁻¹ = a * g) (hh : t * h * t⁻¹ = b * h)
    (hx : x * a = a * x) (hd : d = x * s * x⁻¹ * t⁻¹) (hu : u = x * g * x⁻¹ * h⁻¹)
    (hc : d * (t * u * t⁻¹) = c * (u * (h * d * h⁻¹)))
    (hb : u * (h * d * h⁻¹) * b = b * (u * (h * d * h⁻¹))) : c * b = a := by
  apply mul_right_cancel (b := u * (h * d * h⁻¹))
  rw [mul_assoc c, ← hb, ← mul_assoc c, ← hc]
  have hb' : b = t * h * t⁻¹ * h⁻¹ := by rw [hh,mul_inv_cancel_right]
  rw [hd,hu,hb']
  calc
    _ = x * (s * g * s⁻¹) * s * x⁻¹ * t⁻¹ * h⁻¹ := by group
    _ = _ := by rw [hg, ← mul_assoc x a, hx]; group

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W] {A A' : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}
  {z : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)}
  (M : FullLift Q.projection A'.E.torus z)

private theorem in_dual (t : Points A'.E.torus.R.T) : Q.fullMark t ∈ B.dual := by
  have h := (Q.ambient.model.isDual A'.E.torus.choice).2.1
  rw [Q.ambient.dual_eq] at h
  exact h ⟨t,rfl⟩

/-- The central factor for a lift of the differences is the quotient of the
two cocycles in the matrix data, with the target in the denominator. -/
theorem matrixFactor_mul (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    (hd : Q.fullMark M.d = x * U.s * x⁻¹ * V.s⁻¹)
    (hu : ∀ w, Q.IsWeilDifference U x w (M.u w)) (w : W) :
    Q.ambient.matrixFactor (B := B.toMatrixLGroup) A'.E.torus M w * V.cocycle w = U.cocycle w := by
  obtain ⟨g,k,hg,hk,ha,hu⟩ := hu w
  let T := A'.E.torus
  have ht : Q.fullMark (pull T.twistT.hom (M.u w)) = V.s * Q.fullMark (M.u w) * V.s⁻¹ :=
    (hQ.twist _).symm
  have hw : Q.fullMark (action T.R.T (Q.projection w) M.d) = k * Q.fullMark M.d * k⁻¹ :=
    (ha _).symm
  have hc := congrArg Q.fullMark (M.commutator w)
  simp only [map_mul] at hc
  erw [ht,hw] at hc
  refine commutator_ratio (s := U.s) (t := V.s) (g := g) (h := k)
    (congrArg Prod.fst (U.conj _ hg)) (congrArg Prod.fst (V.conj _ hk))
    (Subgroup.mem_centralizer_iff.mp (U.isCocycle.2.1 w).2 _ hx) hd hu hc ?_
  apply Subgroup.mem_centralizer_iff.mp (V.isCocycle.2.1 w).2
  rw [← hw]
  exact B.dual.mul_mem (Q.in_dual _) (Q.in_dual _)

private theorem central_coordinates {a : W → ComplexGL B.n}
    (ha : Cohomologous B.toMatrixLGroup b a) :
    ∃ t : Points A'.E.torus.R.T, pull A'.E.torus.R.r t = 1 ∧
      ∀ w, a w = b w * Q.fullMark (t * (action A'.E.torus.R.T (Q.projection w) t)⁻¹) := by
  obtain ⟨d,hd,he⟩ := ha
  obtain ⟨t,ht,rfl⟩ := (Q.ambient.central L.quasiSplit.isConnectedReductive A'.E.torus.choice d).mp hd
  have ht' := (sc_iff A'.E.torus t).mp ht
  refine ⟨t,ht',fun w => ?_⟩
  obtain ⟨s,_,hs⟩ := V.split
  obtain ⟨h1,h2⟩ := hs w
  have hmem : (s w) ∈ B.group := V.le h1
  have ha := Q.ambient.conjugate_center (B := B.toMatrixLGroup) A'.E.torus t ht' (s w) hmem
  have h := he (s w) hmem
  rw [h2] at ha h
  let j : Points A'.E.torus.R.T →* ComplexGL B.n := Q.fullMark
  change a w = b w * j ((show Points A'.E.torus.R.T from t) *
    (action A'.E.torus.R.T (Q.projection w) t)⁻¹)
  rw [h,map_mul j,map_inv j (action A'.E.torus.R.T (Q.projection w) t)]
  erw [← ha,mul_inv_rev,inv_inv,mul_inv_rev,mul_assoc (s w).1]
  rfl

private theorem ratio_boundary {G : Type*} [CommGroup G] (c t u : G) (σ : G →* G)
    (h : c * (u * (σ u)⁻¹) = t * (σ t)⁻¹) : c = (u * t⁻¹)⁻¹ * σ (u * t⁻¹) := by
  rw [← eq_mul_inv_iff_mul_eq] at h
  rw [h, map_mul, map_inv, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem factor_is_boundary (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    (hd : Q.fullMark M.d = x * U.s * x⁻¹ * V.s⁻¹)
    (hu : ∀ w, Q.IsWeilDifference U x w (M.u w)) :
    ∃ t, pull A'.E.torus.R.r t = 1 ∧ ∀ w,
      M.factor w = t⁻¹ * action A'.E.torus.R.T (Q.projection w) t := by
  obtain ⟨a,ha,ha'⟩ := Q.central_coordinates U.cohomologous
  obtain ⟨d,hd',hd''⟩ := Q.central_coordinates V.cohomologous
  refine ⟨d * a⁻¹,?_,fun w => ?_⟩
  · rw [map_mul, map_inv (pull A'.E.torus.R.r) a, hd', ha]
    exact mul_inv_cancel (1 : Points A'.E.torus.R.Tsc)
  · apply ratio_boundary (M.factor w) a d (action A'.E.torus.R.T (Q.projection w))
    have he := Q.matrixFactor_mul M hQ hx hd hu w
    have hb := Subgroup.mem_centralizer_iff.mp (Q.cocycle.2.1 w).2 _ (Q.in_dual (M.factor w))
    change Q.fullMark (M.factor w) * V.cocycle w = U.cocycle w at he
    rw [hd'',ha',← mul_assoc,hb,mul_assoc] at he
    apply (Q.ambient.model.isDual A'.E.torus.choice).1
    rw [map_mul]
    exact mul_left_cancel he

variable [IsTopologicalGroup W] [BaireSpace W]

/-- The given difference representatives form a full lift of the marked cycle. -/
def differenceLift (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    FullLift Q.projection A'.E.torus
      ⟨relativePair A'.E.torus d u, P.continuous_relative_cycle Q hQ hx ha hd hu⟩ :=
  ⟨d,u,(inv_inv (pull A'.E.torus.R.r d)).symm,fun _ => rfl⟩

theorem ambientClass_markedClass (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) {C : A.I.Space ≃ₜ* A'.I.Space}
    (hc : A.I.Transports A'.I (markPoints e) C) :
    ambientClass Q.projection A'.E.torus (P.markedClass Q hP hQ agree hp hc) = 1 := by
  obtain ⟨l⟩ := hc.2.1
  obtain ⟨y,hy,ha⟩ := P.aligns_of_lift Q hP hQ agree l
  obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hy ha
  let N := P.differenceLift Q hQ hy ha hd hu
  obtain ⟨t,ht,hw⟩ := Q.factor_is_boundary N hQ hy hd hu
  rw [P.markedClass_eq Q hP hQ agree hp hc hy ha hd hu, obstruction]
  apply inv_eq_one.mp
  rw [N.ambientClass_eq Q.continuous, classOf_eq_one]
  exact ⟨t,Prod.ext (funext hw) ht.symm⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
