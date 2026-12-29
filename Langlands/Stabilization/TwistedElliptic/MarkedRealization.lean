import Langlands.Stabilization.TwistedElliptic.TranslatedDatum

/-! # Realization of a representative of the marked class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W]

namespace TorusDual

variable {p : W →* Gal(AlgebraicClosure F/F)} {T : EndoscopicTorus L}
  {a z : cycles p (T.R.r ≫ T.R.v)}

omit [NumberField F] in
theorem change_of_class_eq (M : FullLift p T z) {d : Points T.R.T} {u : W → Points T.R.T}
    (ha : a.val = relativePair T d u)
    (he : classOf p (T.R.r ≫ T.R.v) a = classOf p (T.R.r ≫ T.R.v) z) :
    ∃ t : Points T.R.T, relativePair T M.d M.u =
      relativePair T (t * d * (pull T.twistT.hom t)⁻¹)
        (fun w => t * u w * (action T.R.T (p w) t)⁻¹) := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,classOf_eq_one] at he
  obtain ⟨b,hb⟩ := he
  obtain ⟨t,ht⟩ := pull_surjective T.image T.closedImage b⁻¹
  refine ⟨t,?_⟩
  rw [M.relative,relativePair_change,ht,inv_inv b,← ha,← hb]
  exact (mul_inv_cancel_left a.val z.val).symm

end TorusDual

namespace MatrixPairing

open private full_central from Langlands.Stabilization.TwistedElliptic.MarkedBoundary
open private full_change weil_change from Langlands.Stabilization.TwistedElliptic.MarkedClass

variable {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n}
  {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}
  {z : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)}
  (M : FullLift Q.projection A'.E.torus z)

/-- An alignment realizing a prescribed pair of full torus coordinates.
The twist is compared modulo the ambient centre. -/
structure LiftRealization (e : A.Mark ≅ A'.Mark) where
  x : ComplexGL B.n
  mem : x ∈ B.dual
  aligns : P.Aligns Q e x
  twist : ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M
  weil : ∀ w, Q.IsWeilDifference U x w (M.u w)

private theorem vertex_comparison {d : Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) :
    (pull A'.E.torus.R.r M.d)⁻¹ = (pull A'.E.torus.R.r d)⁻¹ ↔
      ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * Q.translatedS M := by
  let T := A'.E.torus
  let j : Points T.R.T →* ComplexGL B.n := Q.fullMark
  have h : j (d * M.d⁻¹) ∈ center B.toMatrixLGroup ↔
      (pull T.R.r M.d)⁻¹ = (pull T.R.r d)⁻¹ := by
    refine (full_central Q _).trans ((sc_iff T (d * M.d⁻¹)).trans ?_)
    rw [map_mul, map_inv (pull T.R.r) M.d, mul_inv_eq_one, eq_comm]
    exact (@inv_inj (Points T.R.Tsc) _ (pull T.R.r M.d) (pull T.R.r d)).symm
  rw [← h, map_mul, map_inv j M.d]
  change j d = x * U.s * x⁻¹ * V.s⁻¹ at hd
  change _ ↔ ∃ c ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = c * (j M.d * V.s)
  rw [hd]
  constructor
  · exact fun hc => ⟨_,hc,by rw [← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right]⟩
  · rintro ⟨c,hc,he⟩
    rwa [he, mul_assoc c, mul_inv_cancel_right, mul_inv_cancel_right]

private theorem change_weil (hQ : Q.AmbientMarking) {w : W} {u v : Points A'.E.torus.R.T}
    (hu : Q.IsWeilDifference U x w u)
    (he : pull A'.E.torus.image v = pull A'.E.torus.image u) :
    Q.IsWeilDifference U x w v := by
  obtain ⟨g,h,hg,hh,hact,hu⟩ := hu
  let T := A'.E.torus
  let j : Points T.R.T →* ComplexGL B.n := Q.fullMark
  obtain ⟨t,ht⟩ := (restrict_eq_iff T v u).mp he
  let k := j (v * u⁻¹)
  have hk : k ∈ Q.mark.range := ⟨t,(hQ.norm t).trans (congrArg j ht)⟩
  have hmem : (k⁻¹,(1 : W)) ∈ V.group := V.dual.inv_mem (Q.maximal.2.1 hk)
  refine ⟨g,k⁻¹ * h,hg,?_,fun r => ?_,?_⟩
  · simpa only [Prod.mk_mul_mk,one_mul] using V.group.mul_mem hmem hh
  · have comm (s : Points T.R.T) : k⁻¹ * j s = j s * k⁻¹ :=
      ((Commute.all (v * u⁻¹) s).map j).inv_left.eq
    calc
      _ = k⁻¹ * (h * Q.fullMark r * h⁻¹) * (k⁻¹)⁻¹ := by group
      _ = _ := by
        rw [hact]
        change k⁻¹ * j _ * (k⁻¹)⁻¹ = j _
        rw [comm _,mul_inv_cancel_right]
  · change j u = x * g * x⁻¹ * h⁻¹ at hu
    change j v = x * g * x⁻¹ * (k⁻¹ * h)⁻¹
    rw [mul_inv_rev,inv_inv,← mul_assoc,← hu]
    exact (congrArg j (show v = u * (v * u⁻¹) by rw [mul_comm u,inv_mul_cancel_right v u])).trans
      (map_mul j _ _)

private theorem pair_of_realization (R : P.LiftRealization Q M e)
    {d : Points A'.E.torus.R.T} (hd : Q.fullMark d = R.x * U.s * R.x⁻¹ * V.s⁻¹) :
    relativePair A'.E.torus d M.u = z.val := by
  have h := (Q.vertex_comparison (x := R.x) (U := U) M hd).mpr R.twist
  exact Eq.trans (b := relativePair A'.E.torus M.d M.u) (Prod.ext rfl h.symm) M.relative

variable [IsTopologicalGroup W] [BaireSpace W]

private theorem obstruction_of_realization (R : P.LiftRealization Q M e)
    (hQ : Q.AmbientMarking) {d : Points A'.E.torus.R.T}
    (hd : Q.fullMark d = R.x * U.s * R.x⁻¹ * V.s⁻¹) :
    P.obstruction Q hQ R.mem R.aligns hd R.weil =
      classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) z := by
  let a : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) :=
    ⟨relativePair A'.E.torus d M.u, P.continuous_relative_cycle Q hQ R.mem R.aligns hd R.weil⟩
  have he : a = z := Subtype.ext (P.pair_of_realization Q M R hd)
  exact congrArg (classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)) he

theorem markedClass_eq_iff_realization (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) {C : A.I.Space ≃ₜ* A'.I.Space}
    (hc : A.I.Transports A'.I (markPoints e) C) :
    P.markedClass Q hP hQ agree hp hc = classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) z ↔
      Nonempty (P.LiftRealization Q M e) := by
  constructor
  · intro he
    obtain ⟨l⟩ := hc.2.1
    obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree l
    obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
    rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu,obstruction] at he
    obtain ⟨t,ht⟩ := change_of_class_eq M (d := d) (u := u) rfl he
    obtain ⟨hy,hy'⟩ := (P.aligns_iff_full Q hQ hx ha (y := Q.fullMark t * x)).mpr
      ⟨t,(mul_inv_cancel_right _ _).symm⟩
    refine ⟨⟨_,hy,hy',?_,fun w => ?_⟩⟩
    · exact (Q.vertex_comparison M (full_change Q hd (hQ.twist t))).mp (congrArg Prod.snd ht)
    · exact Q.change_weil hQ (weil_change Q t (hu w)) (congrFun (congrArg Prod.fst ht) w)
  · rintro ⟨R⟩
    obtain ⟨d,_,hd,_⟩ := P.representatives Q hQ hp hc.1 R.mem R.aligns
    exact (P.markedClass_eq Q hP hQ agree hp hc R.mem R.aligns hd R.weil).trans
      (P.obstruction_of_realization Q M R hQ hd)

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
