import Langlands.Stabilization.TwistedElliptic.RatioResidual

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Multiplicative
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization
open Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter ClassFieldTheory.Global
open TorusDual EndoscopicTorus TorusClass TorusClass.AtLevel
open _root_.Langlands.Global
open MarkedIndex (coverMap fullMap coverMap_full)
open private commIso compare_of_lift norm_of_lift from Langlands.Stabilization.TwistedElliptic.MarkedLift
open private full_mem from Langlands.Stabilization.TwistedElliptic.MarkedAmbient
open private separate from Langlands.Stabilization.TwistedElliptic.MatrixTwist

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L}

local notation "T₁" => A.E.torus
local notation "T₂" => A'.E.torus

section

variable {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {e : A.Mark ≅ A'.Mark}

/-- Coordinates of a twisted element relative to a reference matrix.
The inverse restricted coordinate gives the geometric endoscopic character. -/
structure TwistCoordinate (s₀ : ComplexGL B.n) where
  t : TorusDual.Points A.E.torus.R.T
  matrix : U.s = P.fullMark t * s₀
  vertex : pull A.E.torus.j (pull A.E.torus.R.r t)⁻¹ = A.D.κ.val

/-- A lift of the marking acts on the entire dual torus by inverse pullback. -/
theorem aligns_full_of_lift (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (l : A.I.Lift A'.I (markPoints e)) :
    ∃ x ∈ B.dual, P.Aligns Q e x ∧ ∀ t, x * P.fullMark t * x⁻¹ =
      Q.fullMark (dualPullback A'.E.torus.choice A.E.torus.choice (Additive.ofMul l.t.inv) t) := by
  let f := commIso l.t
  have h := P.ambient.model.compare A.E.torus.choice A'.E.torus.choice f
  rw [P.ambient.dual_eq, agree] at h
  obtain ⟨x,hx,he⟩ := h.mp ⟨_,compare_of_lift l⟩
  refine ⟨x⁻¹,inv_mem hx,fun z => ?_,fun t => ?_⟩
  · erw [hP.norm,hQ.norm,dualPullback_comp,← norm_of_lift l,
      ← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.markedChoice f.hom
        (geomTorusMap A'.E.torus.norm) z,← he]
    group
  · let u := dualPullback A'.E.torus.choice A.E.torus.choice f.inv t
    have ht : dualPullback A.E.torus.choice A'.E.torus.choice f.hom u = t := by
      refine MonoidHom.ext fun v => ?_
      let y : Adelic.X A.I.T.R.T := v.toAdd
      change t (ofAdd ((y ≫ f.hom) ≫ f.inv)) = t (ofAdd y)
      rw [Category.assoc,f.hom_inv_id,Category.comp_id]
    have hh : x * Q.fullMark u * x⁻¹ = P.fullMark t :=
      (he u).trans (congrArg P.fullMark ht)
    rw [← hh]
    change x⁻¹ * (x * Q.fullMark u * x⁻¹) * (x⁻¹)⁻¹ = Q.fullMark u
    group

private theorem fixed_transport (l : A.I.Lift A'.I (markPoints e))
    (t : TorusDual.Points A.E.torus.R.T) {ν : Adelic.X A.E.torus.Usc} {ν' : Adelic.X A'.E.torus.Usc}
    (hm : l.MatchesFixed ν ν') :
    pull (T₂).j (pull (T₂).R.r
      (dualPullback (T₂).choice (T₁).choice (commIso l.t).inv t))⁻¹ (ofAdd ν') =
      pull (T₁).j (pull (T₁).R.r t)⁻¹ (ofAdd ν) := by
  have h : (ν ≫ geomTorusMap A.I.T.j) ≫ coverMap l = ν' ≫ geomTorusMap A'.I.T.j :=
    congrArg Additive.ofMul hm
  let y := ν ≫ geomTorusMap A.I.T.j
  let y' := ν' ≫ geomTorusMap A'.I.T.j
  have he : (y ≫ geomTorusMap A.I.T.R.r) ≫ fullMap l = y' ≫ geomTorusMap A'.I.T.R.r := by
    rw [Category.assoc,← coverMap_full l,← Category.assoc]
    exact congrArg (fun a => a ≫ geomTorusMap A'.I.T.R.r) h
  have hi : fullMap l ≫ (commIso l.t).inv = 𝟙 _ := (commIso l.t).hom_inv_id
  have hu : (y' ≫ geomTorusMap A'.I.T.R.r) ≫ (commIso l.t).inv = y ≫ geomTorusMap A.I.T.R.r := by
    rw [← he,Category.assoc,Category.assoc,hi,Category.comp_id]
  exact congrArg (fun m => (t (ofAdd m))⁻¹) hu

variable {s₀ : ComplexGL B.n}

/-- A centralizing reference and toral coordinate force the cocharacter twist to be trivial. -/
theorem twistX_one_of_coordinate (hP : P.AmbientMarking) (a : P.TwistCoordinate s₀)
    (hs : ∀ x ∈ B.dual, Commute x s₀) : (T₁).twistX = 1 := by
  refine LinearEquiv.ext fun y => separate fun z => ?_
  have he : Commute (P.fullMark z) U.s := by
    rw [a.matrix]
    exact ((Commute.all z a.t).map P.fullMark).mul_right (hs _ (full_mem P z))
  have hz := hP.twist z
  rw [← he.eq,mul_inv_cancel_right] at hz
  exact DFunLike.congr_fun ((P.ambient.model.isDual (T₁).choice).1 hz.symm) (ofAdd y)

theorem push_surjective_of_coordinate (hP : P.AmbientMarking) (a : P.TwistCoordinate s₀)
    (hs : ∀ x ∈ B.dual, Commute x s₀) :
    Function.Surjective (push ((T₁).R.r ≫ (T₁).R.v)) := by
  intro x
  have h := (T₁).image_twist_sum_zero 1 (by rw [pow_one,P.twistX_one_of_coordinate hP a hs]) x.toAdd
  simp only [Finset.sum_range_one,pow_zero] at h
  change cocharacterMap (T₁).image x.toAdd = 0 at h
  have hx := (T₁).cocharacterMap_image_injective (h.trans (map_zero _).symm)
  exact ⟨1,(map_one _).trans (congrArg ofAdd hx.symm)⟩

private theorem ratio_vertex {G : Type*} [CommGroup G] (a b : G) :
    (a * b⁻¹)⁻¹ = a⁻¹ / b⁻¹ := by rw [div_eq_mul_inv,mul_inv_rev,mul_comm]

theorem geometric_of_coordinates (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (a : P.TwistCoordinate s₀) (a' : Q.TwistCoordinate s₀) (hs : ∀ x ∈ B.dual, Commute x s₀)
    (l : A.I.Lift A'.I (markPoints e)) :
    ∃ x ∈ B.dual, P.Aligns Q e x ∧ ∃ d, Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹ ∧
      ∀ ν', pull (T₂).j (pull (T₂).R.r d)⁻¹ (ofAdd ν') = geometricRatio l A'.geometric ν' := by
  obtain ⟨x,hx,ha,hf⟩ := P.aligns_full_of_lift Q hP hQ agree l
  let t : TorusDual.Points A'.E.torus.R.T := dualPullback (T₂).choice (T₁).choice (commIso l.t).inv a.t
  refine ⟨x,hx,ha,t * a'.t⁻¹,?_,fun ν' => ?_⟩
  · have ht : x * P.fullMark a.t * x⁻¹ = Q.fullMark t := hf a.t
    have hj : Q.fullMark (t * a'.t⁻¹) = Q.fullMark t * (Q.fullMark a'.t)⁻¹ :=
      (map_mul Q.fullMark t a'.t⁻¹).trans (congrArg (Q.fullMark t * ·) (map_inv Q.fullMark a'.t))
    rw [a.matrix,a'.matrix,hj,← ht]
    have he := (hs x hx).inv_left.eq
    rw [← mul_assoc x (P.fullMark a.t) s₀,
      mul_assoc (x * P.fullMark a.t) s₀ x⁻¹,← he]
    group
  · have hm := (exists_matching_source l A'.geometric ν').choose_spec
    have he := fixed_transport l a.t hm
    rw [a.vertex] at he
    rw [map_mul,map_inv (pull (T₂).R.r) a'.t,ratio_vertex (pull (T₂).R.r t) (pull (T₂).R.r a'.t),
      map_div, a'.vertex, MonoidHom.div_apply]
    exact congrArg (· / A'.D.κ.val (ofAdd ν')) he

end

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology levelFintype
  WeilTower.absolute_baire

variable {h₀ : FundamentalClass.Restriction arithmeticClasses}
  (S : WeilMapSystem arithmeticClasses F (AlgebraicClosure F) h₀)
  {B : TwistedMatrixLGroup S.WeilGroup} {b : S.WeilGroup → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  (hp : Q.projection = S.toGalois.toMonoidHom) (K : Level F) {s₀ : ComplexGL B.n}

theorem arithmeticTests_of_coordinates (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark) (hp' : P.projection = Q.projection)
    (a : P.TwistCoordinate s₀) (a' : Q.TwistCoordinate s₀) (hs : ∀ x ∈ B.dual, Commute x s₀) :
    P.ArithmeticTests Q (Q.absoluteLevel S hp K) := by
  apply (arithmeticTests_iff_geometric S P Q hp K hP hQ agree hp'
    (Q.push_surjective_of_coordinate hQ a' hs)).mpr
  intro e C hc
  obtain ⟨l⟩ := hc.2.1
  exact ⟨l,P.geometric_of_coordinates Q hP hQ agree a a' hs l⟩

include hp K in
theorem characterComparison_of_coordinates (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark) (hp' : P.projection = Q.projection)
    (a : P.TwistCoordinate s₀) (a' : Q.TwistCoordinate s₀) (hs : ∀ x ∈ B.dual, Commute x s₀)
    (ht : A.I.Functorial A'.I) : P.CharacterComparison Q :=
  P.characterComparison_of_tests Q (Q.absoluteLevel S hp K) hP hQ agree hp' ht preCharacter
    (arithmeticTests_of_coordinates S P Q hp K hP hQ agree hp' a a' hs)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
