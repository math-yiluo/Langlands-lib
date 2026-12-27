import Langlands.Stabilization.TwistedElliptic.MarkedAmbient

/-! # Aligning the marked dual tori from a geometric lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot WeylPoints TorusResolution
  Elliptic Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
  GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {L : QuasiSplitChart F}

private def commIso {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure S.toGrp ≅ overClosure T.toGrp) : geometric S ≅ geometric T where
  hom := Additive.ofMul f.hom
  inv := Additive.ofMul f.inv
  hom_inv_id := congrArg Additive.ofMul f.hom_inv_id
  inv_hom_id := congrArg Additive.ofMul f.inv_hom_id

private theorem ambient_ext {T : EndoscopicTorus L}
    {f g : overClosure T.R.T.toGrp ⟶ overClosure L.group}
    (h : ∀ a, atGeom f a = atGeom g a) : f = g := by
  have : Smooth (overClosure T.R.T.toGrp).X.hom := T.isSplitTorus.smooth
  have : IsReduced (overClosure T.R.T.toGrp).X.left :=
    AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field (AlgebraicClosure F) _
      (overClosure T.R.T.toGrp).X.hom
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  have hz := h (geomEquiv T.R.T.toGrp z)
  unfold atGeom at hz
  rw [MulEquiv.symm_apply_apply] at hz
  exact (geomEquiv L.group).injective hz

variable [NumberField F] {A A' : EllipticEndoscopy L}
  {e : A.Mark ≅ A'.Mark}

private theorem compare_of_lift (d : A.I.Lift A'.I (markPoints e)) :
    A.E.torus.choice.IsConjugationComparison (AlgebraicClosure F) A'.E.torus.choice
      ((geomEquiv L.group).symm d.x) (commIso d.t) := by
  change (GroupScheme.baseChange (toAlgebraicClosure F)).map A.E.torus.R.t ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm d.x)).hom = d.t.hom ≫
      (GroupScheme.baseChange (toAlgebraicClosure F)).map A'.E.torus.R.t
  apply ambient_ext (T := A.E.torus)
  intro a
  rw [atGeom_comp', atGeom_comp', WeylComparison.atGeom_innerIso, MulEquiv.apply_symm_apply,
    ← onPoints_eq_atGeom, ← onPoints_eq_atGeom]
  exact (d.ambient a).symm

private theorem norm_of_lift (d : A.I.Lift A'.I (markPoints e)) :
    (commIso d.t).hom ≫ geomTorusMap A'.E.torus.norm = geomTorusMap A.E.torus.norm ≫ e.hom := by
  apply hom_ext_atGeom A.E.torus.isSplitTorus A'.H.isSplitTorus
  intro a
  change atGeom (d.t.hom ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map
      A'.E.torus.norm) a = atGeom ((GroupScheme.baseChange (toAlgebraicClosure F)).map
      A.E.torus.norm ≫ CommGroupScheme.groupHom e.hom) a
  rw [atGeom_comp', atGeom_comp', ← onPoints_eq_atGeom, ← onPoints_eq_atGeom]
  exact d.target a

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- A lift of a geometric transport supplies an alignment in the ambient dual group. -/
theorem aligns_of_lift (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (d : A.I.Lift A'.I (markPoints e)) : ∃ x ∈ B.dual, P.Aligns Q e x := by
  let f := commIso d.t
  have h := P.ambient.model.compare A.E.torus.choice A'.E.torus.choice f
  rw [P.ambient.dual_eq, agree] at h
  obtain ⟨x,hx,he⟩ := h.mp ⟨_,compare_of_lift d⟩
  refine ⟨x⁻¹,inv_mem hx,fun z => ?_⟩
  erw [hP.norm, hQ.norm, dualPullback_comp, ← norm_of_lift d,
    ← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.markedChoice f.hom
      (geomTorusMap A'.E.torus.norm) z, ← he]
  group

variable {x y : ComplexGL B.n}

private theorem centralizes_iff {D : Type*} [Group D] {x y a b : D}
    (h : x * a * x⁻¹ = b) : y * a * y⁻¹ = b ↔ b * (y * x⁻¹) = y * x⁻¹ * b := by
  rw [← h]
  constructor
  · intro h'
    calc
      _ = (y * a * y⁻¹) * (y * x⁻¹) := by rw [h']
      _ = _ := by group
  · intro h'
    apply mul_right_cancel (b := y * x⁻¹)
    rw [h']
    group

/-- All alignments at a fixed geometric marking form one coset of the full dual torus. -/
theorem aligns_iff_full (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x) :
    y ∈ B.dual ∧ P.Aligns Q e y ↔ y * x⁻¹ ∈ Q.fullMark.range := by
  rw [← hQ.centralizer, Subgroup.mem_inf, Subgroup.mul_mem_cancel_right _ (inv_mem hx),
    Subgroup.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z => ?_⟩
  · obtain ⟨t,rfl⟩ := hz
    exact (centralizes_iff (ha t)).mp (h t)
  · exact (centralizes_iff (ha z)).mpr (h _ ⟨z,rfl⟩)

private theorem commutator {D : Type*} [Group D] {x a b s t : D}
    (h : x * a * x⁻¹ = b) (hs : s * a = a * s) (ht : t * b = b * t) :
    b * (x * s * x⁻¹ * t⁻¹) = x * s * x⁻¹ * t⁻¹ * b := by
  have h' : b * (x * s * x⁻¹) = x * s * x⁻¹ * b := by
    rw [← h]
    calc
      _ = x * (a * s) * x⁻¹ := by group
      _ = _ := by rw [← hs]; group
  rw [← mul_assoc, h', mul_assoc _ b, mul_assoc _ t⁻¹, (Commute.inv_left (show Commute t b from ht)).eq]

/-- The relative twisted element is a point of the full target torus before any
central correction is imposed. -/
theorem twistDifference_mem (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x) :
    x * U.s * x⁻¹ * V.s⁻¹ ∈ Q.fullMark.range := by
  rw [← hQ.centralizer]
  constructor
  · have hs := B.dual.mul_mem U.s_mem (B.dual.inv_mem V.s_mem)
    have h := B.dual.mul_mem (B.dual.mul_mem hx (U.s_conj_mem_dual (inv_mem hx))) hs
    rwa [show x * (U.s * x⁻¹ * U.s⁻¹) * (U.s * B.twist⁻¹ * (V.s * B.twist⁻¹)⁻¹) =
      x * U.s * x⁻¹ * V.s⁻¹ by group] at h
  · refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨t,rfl⟩
    exact commutator (ha t) (U.commute_s_of_mem_dual (P.mark_le ⟨_,rfl⟩))
      (V.commute_s_of_mem_dual (Q.mark_le ⟨_,rfl⟩))

private theorem twist_iff {D : Type*} [Group D] (x a s t c : D) :
    a * x * s * (a * x)⁻¹ = c * t ↔ a * (x * s * x⁻¹ * t⁻¹) = c * (t * a * t⁻¹) := by
  constructor
  · intro h
    calc
      _ = (a * x * s * (a * x)⁻¹) * a * t⁻¹ := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = a * (x * s * x⁻¹ * t⁻¹) * t * a⁻¹ := by group
      _ = _ := by rw [h]; group

/-- Simultaneous correction by one point of the target torus. The first equation
is in the full torus modulo the ambient centre. The second is the Weil lift test. -/
def TorusCorrection (x : ComplexGL B.n) : Prop :=
  ∃ z : TorusDualPoints A'.E.torus.choice,
    (∃ c ∈ center B.toMatrixLGroup,
      Q.fullMark z * (x * U.s * x⁻¹ * V.s⁻¹) = c * Q.fullMark
        (dualPullback A'.E.torus.choice A'.E.torus.choice A'.E.torus.geomTwist.hom z)) ∧
    ∀ w, (Q.fullMark z * x)⁻¹ * (MatrixSection.ofDatum V).c w * (Q.fullMark z * x) *
      ((MatrixSection.ofDatum U).c w)⁻¹ ∈ U.dual

theorem sectionMatch_iff_correction (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    (ha : P.Aligns Q e x) : P.SectionMatch Q e ↔ TorusCorrection (U := U) Q x := by
  constructor
  · rintro ⟨y,hy,hb,⟨c,hc,hs⟩,hw⟩
    obtain ⟨z,hz⟩ := (P.aligns_iff_full Q hQ hx ha).mp ⟨hy,hb⟩
    have he : Q.fullMark z * x = y := by rw [hz]; group
    refine ⟨z,⟨c,hc,?_⟩,by rw [he]; exact hw⟩
    rw [← hQ.twist, ← twist_iff, he, hs]
  · rintro ⟨z,⟨c,hc,hs⟩,hw⟩
    have hy := (P.aligns_iff_full Q (y := Q.fullMark z * x) hQ hx ha).mpr
      ⟨z, by rw [mul_inv_cancel_right]⟩
    refine ⟨_,hy.1,hy.2,⟨c,hc,?_⟩,hw⟩
    rw [twist_iff, hQ.twist, hs]

/-- The comparison reduces to equality of adelic characters versus the simultaneous
correction at any one alignment, only for canonically transported complexes. -/
theorem characterComparison_iff (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) (ht : A.I.Functorial A'.I) :
    P.CharacterComparison Q ↔
      ∀ (e : A.Mark ≅ A'.Mark) C, A.I.Transports A'.I (markPoints e) C →
      ∀ x ∈ B.dual, P.Aligns Q e x →
      ((∀ z, A'.D.character (C z) = A.D.character z) ↔ TorusCorrection (U := U) Q x) := by
  constructor
  · intro h e C hc x hx ha
    rw [← P.sectionMatch_iff_correction Q hQ hx ha, ← h e]
    refine ⟨fun hz => ⟨C,hc,hz⟩, ?_⟩
    rintro ⟨D,hd,hz⟩
    rw [PreIndex.canonical_unique A.I A'.I hc.2 hd.2]
    exact hz
  · intro h e
    constructor
    · rintro ⟨C,hc,hz⟩
      obtain ⟨d⟩ := hc.2.1
      obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree d
      exact (P.sectionMatch_iff_correction Q hQ hx ha).mpr ((h e C hc x hx ha).mp hz)
    · intro he
      have hr := P.related_of_markings Q hP hQ agree hp he
      obtain ⟨C,hc⟩ := ht.1 _ hr
      obtain ⟨x,hx,ha⟩ := (P.sectionMatch_iff Q e).mp he
      exact ⟨C,⟨hr,hc⟩,(h e C ⟨hr,hc⟩ x hx.1 ha).mpr
        ((P.sectionMatch_iff_correction Q hQ hx.1 ha).mp he)⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
