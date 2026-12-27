import Langlands.Stabilization.TwistedElliptic.MarkedWeil

/-! # The abelian boundary test for a marked equivalence -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Elliptic
  Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A A' : EllipticEndoscopy L} {W : Type u} [Group W]

/-- The two components are trivialized by the same dual torus point, modulo
the ambient centre for the first and the image of the dual norm for the second. -/
def IsBoundary (A : EllipticEndoscopy L) (p : W →* Gal(AlgebraicClosure F/F))
    (d : TorusDualPoints A.E.torus.choice) (u : W → TorusDualPoints A.E.torus.choice) : Prop :=
  ∃ z : TorusDualPoints A.E.torus.choice,
    toScDual A.E.torus.choice (z * d * (A.E.torus.dualTwist z)⁻¹) = 1 ∧
    ∀ w, ∃ t, dualPullback A.E.torus.choice A.markedChoice (geomTorusMap A.E.torus.norm) t =
      z * u w * (PairLift.act A.E.torus.choice (p w) z)⁻¹

variable [TopologicalSpace W] {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n}
  {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x y : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}

private theorem full_central (z : TorusDualPoints A'.E.torus.choice) :
    Q.fullMark z ∈ center B.toMatrixLGroup ↔ toScDual A'.E.torus.choice z = 1 := by
  refine (Q.ambient.central L.quasiSplit.isConnectedReductive A'.E.torus.choice
    (Q.fullMark z)).trans ?_
  constructor
  · rintro ⟨t,ht,he⟩
    have htz := (Q.ambient.model.isDual A'.E.torus.choice).1 he
    exact htz ▸ ht
  · exact fun h => ⟨z,h,rfl⟩

private theorem full_marked (hQ : Q.AmbientMarking) (z : TorusDualPoints A'.E.torus.choice) :
    Q.fullMark z ∈ V.dual ↔
      ∃ t, dualPullback A'.E.torus.choice A'.markedChoice (geomTorusMap A'.E.torus.norm) t = z := by
  rw [← Q.mem_mark_iff hQ (show Q.fullMark z ∈ Q.fullMark.range from ⟨z,rfl⟩)]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,(Q.ambient.model.isDual A'.E.torus.choice).1 ((hQ.norm t).symm.trans ht)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,hQ.norm t⟩

private theorem full_mul (s t r : TorusDualPoints A'.E.torus.choice) :
    Q.fullMark (s * t * r⁻¹) = Q.fullMark s * Q.fullMark t * (Q.fullMark r)⁻¹ := by
  erw [map_mul, map_mul, map_inv Q.fullMark r]

private theorem twist_test (hQ : Q.AmbientMarking) {d : TorusDualPoints A'.E.torus.choice}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (z : TorusDualPoints A'.E.torus.choice) :
    toScDual A'.E.torus.choice (z * d * (A'.E.torus.dualTwist z)⁻¹) = 1 ↔
      ∃ c ∈ center B.toMatrixLGroup,
        Q.fullMark z * x * U.s * (Q.fullMark z * x)⁻¹ = c * V.s := by
  have he : Q.fullMark (A'.E.torus.dualTwist z) = V.s * Q.fullMark z * V.s⁻¹ :=
    (hQ.twist z).symm
  rw [← Q.full_central, Q.full_mul, he, hd]
  have h : Q.fullMark z * (x * U.s * x⁻¹ * V.s⁻¹) * (V.s * Q.fullMark z * V.s⁻¹)⁻¹ =
      Q.fullMark z * x * U.s * (Q.fullMark z * x)⁻¹ * V.s⁻¹ := by group
  rw [h]
  constructor
  · intro hc
    exact ⟨_,hc,by group⟩
  · rintro ⟨c,hc,heq⟩
    rwa [heq,mul_inv_cancel_right]

private theorem lift_iff {D : EndoscopicDatum B b} {w : W} {h : ComplexGL B.n}
    (hh : (h,w) ∈ D.group) (g : ComplexGL B.n) : (g,w) ∈ D.group ↔ g * h⁻¹ ∈ D.dual := by
  rw [← Subgroup.mul_mem_cancel_right _ (D.group.inv_mem hh)]
  change (g * h⁻¹,w * w⁻¹) ∈ D.group ↔ _
  rw [mul_inv_cancel]
  rfl

private theorem weil_test (hQ : Q.AmbientMarking) {u : TorusDualPoints A'.E.torus.choice} {w : W}
    (hu : Q.IsWeilDifference U x w u) (z : TorusDualPoints A'.E.torus.choice) :
    ∃ g, (g,w) ∈ U.group ∧
      ((∃ t, dualPullback A'.E.torus.choice A'.markedChoice (geomTorusMap A'.E.torus.norm) t =
          z * u * (PairLift.act A'.E.torus.choice (Q.projection w) z)⁻¹) ↔
        (Q.fullMark z * x * g * (Q.fullMark z * x)⁻¹,w) ∈ V.group) := by
  obtain ⟨g,h,hg,hh,ha,hu⟩ := hu
  refine ⟨g,hg,?_⟩
  rw [← Q.full_marked hQ, Q.full_mul, ← ha, hu, lift_iff hh]
  group

private theorem dual_ofDatum (D : EndoscopicDatum B b) : (MatrixSection.ofDatum D).H = D.dual :=
  SetLike.coe_injective ((MatrixSection.ofDatum D).H_eq.trans D.dual_eq.symm)

private theorem equivalence_of_lifts (hy : y ∈ B.dual)
    (hz : ∃ c ∈ center B.toMatrixLGroup, y * U.s * y⁻¹ = c * V.s)
    (h : ∀ w, ∃ g, (g,w) ∈ U.group ∧ (y * g * y⁻¹,w) ∈ V.group) :
    U.IsEquivalence V y := by
  have hs : (MatrixSection.ofDatum U).Conjugates (MatrixSection.ofDatum V) y := ⟨hy,hz⟩
  refine ⟨hy, ?_, hz⟩
  ext ⟨a,w⟩
  obtain ⟨g,hg,hk⟩ := h w
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
    ConjAct.toConjAct_smul]
  simp only [MonoidHom.inl_apply, Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_inv, inv_one,
    one_mul, mul_one]
  rw [lift_iff hg, lift_iff hk, ← dual_ofDatum, ← dual_ofDatum]
  constructor
  · intro hmem
    have hh := hs.conj_mem hmem
    rwa [show y * (y⁻¹ * a * y * g⁻¹) * y⁻¹ = a * (y * g * y⁻¹)⁻¹ by group] at hh
  · intro hmem
    have hh := hs.symm.conj_mem hmem
    rwa [show y⁻¹ * (a * (y * g * y⁻¹)⁻¹) * y⁻¹⁻¹ = y⁻¹ * a * y * g⁻¹ by group] at hh

/-- A fixed choice of torus representatives tests the equivalence at this marking.
The boundary condition itself only involves homomorphisms of abelian groups. -/
theorem sectionMatch_iff_boundary (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    (ha : P.Aligns Q e x) {d : TorusDualPoints A'.E.torus.choice}
    {u : W → TorusDualPoints A'.E.torus.choice}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    P.SectionMatch Q e ↔ IsBoundary A' Q.projection d u := by
  rw [P.sectionMatch_iff]
  constructor
  · rintro ⟨y,hy,hb⟩
    obtain ⟨z,hz⟩ := (P.aligns_iff_full Q hQ hx ha).mp ⟨hy.1,hb⟩
    have he : Q.fullMark z * x = y := by rw [hz]; group
    refine ⟨z,(Q.twist_test hQ hd z).mpr ?_,fun w => ?_⟩
    · rw [he]
      exact hy.2.2
    obtain ⟨g,hg,hw⟩ := Q.weil_test hQ (hu w) z
    rw [hw,he]
    exact (mem_conj_iff hy.2.1 g w).mp hg
  · rintro ⟨z,hz,hw⟩
    have hy := (P.aligns_iff_full Q (y := Q.fullMark z * x) hQ hx ha).mpr
      ⟨z, by rw [mul_inv_cancel_right]⟩
    refine ⟨_,equivalence_of_lifts hy.1 ((Q.twist_test hQ hd z).mp hz) ?_,hy.2⟩
    intro w
    obtain ⟨g,hg,he⟩ := Q.weil_test hQ (hu w) z
    exact ⟨g,hg,he.mp (hw w)⟩

/-- Existence of representatives for the two components at a geometric transport. -/
theorem representatives (hQ : Q.AmbientMarking) (hp : P.projection = Q.projection)
    (hr : A.I.Related A'.I (markPoints e)) (hx : x ∈ B.dual) (ha : P.Aligns Q e x) :
    ∃ d, ∃ u : W → TorusDualPoints A'.E.torus.choice,
      Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹ ∧ ∀ w, Q.IsWeilDifference U x w (u w) := by
  obtain ⟨d,hd⟩ := P.twistDifference_mem Q hQ hx ha
  choose u hu using P.exists_weilDifference Q hQ hp hr hx ha
  exact ⟨d,u,hd,hu⟩

/-- Reduction to detecting the abelian boundary by the transported adelic characters. -/
theorem characterComparison_iff_boundary (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) (ht : A.I.Functorial A'.I) :
    P.CharacterComparison Q ↔
      ∀ (e : A.Mark ≅ A'.Mark) C, A.I.Transports A'.I (markPoints e) C →
      ∀ x ∈ B.dual, P.Aligns Q e x →
      ∀ d (u : W → TorusDualPoints A'.E.torus.choice), Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹ →
        (∀ w, Q.IsWeilDifference U x w (u w)) →
        ((∀ z, A'.D.character (C z) = A.D.character z) ↔ IsBoundary A' Q.projection d u) := by
  rw [P.characterComparison_iff Q hP hQ agree hp ht]
  constructor
  · intro h e C hc x hx ha d u hd hu
    rw [← P.sectionMatch_iff_boundary Q hQ hx ha hd hu,
      P.sectionMatch_iff_correction Q hQ hx ha]
    exact h e C hc x hx ha
  · intro h e C hc x hx ha
    obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
    rw [← P.sectionMatch_iff_correction Q hQ hx ha,
      P.sectionMatch_iff_boundary Q hQ hx ha hd hu]
    exact h e C hc x hx ha d u hd hu

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
