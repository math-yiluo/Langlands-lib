import Langlands.Stabilization.TwistedElliptic.MarkedContinuity

/-! # A class of the dual complex attached to a geometric marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Multiplicative Endoscopy.Principal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

universe u

variable {F : Type} [Field F] {L : QuasiSplitChart F} {W : Type u} [Group W]

namespace TorusDual

section

variable {G H : Type*} [CommGroup G] [CommGroup H] (C : TorusComplex W G H)

private theorem cycle_mul {a b : (W → G) × H} (ha : C.IsCycle a) (hb : C.IsCycle b)
    (hr : C.regular (a * b).1) : C.IsCycle (a * b) := by
  refine ⟨hr,fun v w => ?_,fun w => ?_⟩
  · simp only [Prod.fst_mul, Pi.mul_apply, ha.2.1, hb.2.1, map_mul]
    ac_rfl
  · simp only [Prod.fst_mul, Pi.mul_apply, Prod.snd_mul, map_mul, ha.2.2, hb.2.2, mul_inv_rev]
    ac_rfl

private theorem cycle_inv {a : (W → G) × H} (ha : C.IsCycle a) (hr : C.regular a⁻¹.1) :
    C.IsCycle a⁻¹ := by
  refine ⟨hr,fun v w => ?_,fun w => ?_⟩
  · simp only [Prod.fst_inv, Pi.inv_apply, ha.2.1, mul_inv_rev, map_inv, mul_comm]
  · simp only [Prod.fst_inv, Pi.inv_apply, Prod.snd_inv, map_inv, ha.2.2, mul_inv_rev, mul_comm]

private def differential : G →* (W → G) × H where
  toFun := C.boundary
  map_one' := by ext <;> simp [TorusComplex.boundary]
  map_mul' x y := by
    refine Prod.ext (funext fun w => ?_) (map_mul C.d x y)
    simp only [TorusComplex.boundary, Prod.fst_mul, Pi.mul_apply, mul_inv_rev, map_mul]
    ac_rfl

private theorem cycle_boundary (x : G) (hr : C.regular (C.boundary x).1) :
    C.IsCycle (C.boundary x) := by
  refine ⟨hr,fun v w => ?_,fun w => ?_⟩
  · simp only [TorusComplex.boundary, map_mul, map_inv, MulAut.mul_apply,
      ← mul_assoc, mul_inv_cancel_right]
  · simp only [TorusComplex.boundary, map_mul, map_inv, C.equivariant]

private def cycleGroup (h₁ : C.regular 1)
    (h₂ : ∀ a b, C.regular a → C.regular b → C.regular (a * b))
    (h₃ : ∀ a, C.regular a → C.regular a⁻¹) : Subgroup ((W → G) × H) where
  carrier := {a | C.IsCycle a}
  one_mem' := by
    refine ⟨h₁, fun _ _ => ?_, fun _ => ?_⟩ <;> simp
  mul_mem' {a b} ha hb := cycle_mul C ha hb (h₂ a.1 b.1 ha.1 hb.1)
  inv_mem' {a} ha := cycle_inv C ha (h₃ a.1 ha.1)

private def boundaryGroup (Z : Subgroup ((W → G) × H)) : Subgroup Z :=
  (differential C).range.comap Z.subtype

private theorem mem_boundaryGroup (Z : Subgroup ((W → G) × H)) (a : Z) :
    a ∈ boundaryGroup C Z ↔ ∃ y, a.val = C.boundary y := by
  change (∃ y, C.boundary y = a.val) ↔ _
  exact exists_congr fun _ => eq_comm

end

variable [TopologicalSpace W] {S R : CommGroupScheme (Spec (CommRingCat.of F))}
  (p : W →* Gal(AlgebraicClosure F/F)) (f : R.toGrp ⟶ S.toGrp)

/-- Continuous total cocycles in degree one on the dual of `R → S`. -/
def cycles : Subgroup ((W → Points S) × Points R) :=
  cycleGroup (weilComplex (W := W) p f) (fun _ => continuous_const)
    (fun _ _ ha hb t => (ha t).mul (hb t))
    (fun _ ha t => (ha t).inv)

/-- With toric source of the dual differential, all zero-cochains
have continuous coboundary for continuous `p`. -/
theorem boundary_mem [NumberField F] (hp : Continuous p) (hs : IsTorus S.toGrp) (x : Points S) :
    (weilComplex p f).boundary x ∈ cycles p f := by
  apply cycle_boundary (weilComplex p f) x
  intro v
  change Continuous fun w => (x v)⁻¹ * action S (p w) x v
  apply continuous_const.mul
  have hl := Endoscopy.LocalDuality.isLocallyConstant_torusAction F (AlgebraicClosure F) S hs
  have hc := hl.comp_continuous hp.inv
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq] at hc ⊢
  intro w
  filter_upwards [hc w] with u hu
  change Adelic.latticeAction S (p u)⁻¹ = Adelic.latticeAction S (p w)⁻¹ at hu
  change x (ofAdd (Adelic.latticeAction S (p u)⁻¹ v.toAdd)) =
    x (ofAdd (Adelic.latticeAction S (p w)⁻¹ v.toAdd))
  rw [hu]

def boundaries : Subgroup (cycles p f) :=
  boundaryGroup (weilComplex (W := W) p f) (cycles p f)

instance boundaries_normal : (boundaries p f).Normal where
  conj_mem n hn g := by
    rw [mul_comm g n, mul_inv_cancel_right]
    exact hn

abbrev H1 := cycles p f ⧸ boundaries p f

def classOf : cycles p f →* H1 p f := QuotientGroup.mk' (boundaries p f)

theorem classOf_eq_one (a : cycles p f) :
    classOf p f a = 1 ↔ ∃ y, a.val = (weilComplex p f).boundary y := by
  refine (QuotientGroup.eq_one_iff (N := boundaries p f) a).trans ?_
  exact mem_boundaryGroup (weilComplex p f) (cycles p f) a

theorem classOf_eq (a b : cycles p f) {y : Points S}
    (h : b.val = a.val * (weilComplex p f).boundary y) : classOf p f a = classOf p f b := by
  apply inv_mul_eq_one.mp
  rw [← map_inv, ← map_mul]
  apply (classOf_eq_one p f _).mpr
  refine ⟨y,?_⟩
  change a.val⁻¹ * b.val = _
  rw [h]
  exact inv_mul_cancel_left a.val ((weilComplex p f).boundary y)

private theorem shift₀ {G : Type*} [CommGroup G] (a b c : G) :
    a * b * c⁻¹ = b * ((a⁻¹)⁻¹ * (c⁻¹)) := by
  rw [inv_inv, mul_comm a b, mul_assoc]

private theorem shift₁ {G : Type*} [CommGroup G] (a b c : G) :
    (a * b * c⁻¹)⁻¹ = b⁻¹ * (a * c⁻¹)⁻¹ := by
  rw [mul_comm a b, mul_assoc, mul_inv_rev, mul_comm]

/-- Changing the full torus lift by `z` multiplies the pair by the
boundary of the inverse of its restriction to the image torus. -/
theorem relativePair_change (T : EndoscopicTorus L) (z d : Points T.R.T)
    (u : W → Points T.R.T) :
    relativePair T (z * d * (pull T.twistT.hom z)⁻¹)
      (fun w => z * u w * (action T.R.T (p w) z)⁻¹) =
    relativePair T d u *
      (weilComplex p (T.R.r ≫ T.R.v)).boundary (pull T.image z)⁻¹ := by
  apply Prod.ext
  · funext w
    change pull T.image (z * u w * (action T.R.T (p w) z)⁻¹) =
      pull T.image (u w) * (((pull T.image z)⁻¹)⁻¹ * action T.R.V (p w) (pull T.image z)⁻¹)
    refine (shift₀ (pull T.image z) (pull T.image (u w))
      (pull T.image (action T.R.T (p w) z))).trans ?_
    rw [pull_action T.image]
    rfl
  · change (pull T.R.r (z * d * (pull T.twistT.hom z)⁻¹))⁻¹ =
      (pull T.R.r d)⁻¹ * pull (T.R.r ≫ T.R.v) (pull T.image z)⁻¹
    have h := (pull_comp T.R.r T.R.v (pull T.image z)).trans
      (congrArg (pull T.R.r) (pull_difference T z))
    refine (shift₁ (pull T.R.r z) (pull T.R.r d) (pull T.R.r (pull T.twistT.hom z))).trans ?_
    exact congrArg (fun t => (pull T.R.r d)⁻¹ * t⁻¹) h.symm

end TorusDual

namespace MatrixPairing

open TorusDual Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable [NumberField F] [TopologicalSpace W] {A A' : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)
  {x : ComplexGL B.n} {e : A.Mark ≅ A'.Mark}
  [IsTopologicalGroup W] [BaireSpace W]

/-- The obstruction to matching two sections at a fixed geometric marking. -/
def obstruction (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    TorusDual.H1 Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) :=
  classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)
    ⟨relativePair A'.E.torus d u, P.continuous_relative_cycle Q hQ hx ha hd hu⟩

theorem sectionMatch_iff_obstruction (hQ : Q.AmbientMarking) (hx : x ∈ B.dual)
    (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    P.SectionMatch Q e ↔ P.obstruction Q hQ hx ha hd hu = 1 := by
  rw [obstruction, classOf_eq_one]
  exact P.sectionMatch_iff_total Q hQ hx ha hd hu

private theorem conjugate_change {G : Type*} [Group G] (x g h z : G) :
    z * (x * g * x⁻¹ * h⁻¹) * (h * z * h⁻¹)⁻¹ =
      z * x * g * (z * x)⁻¹ * h⁻¹ := by group

omit [IsTopologicalGroup W] [BaireSpace W] in
private theorem full_change {g h : ComplexGL B.n} {d : Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * g * x⁻¹ * h⁻¹)
    {z t : Points A'.E.torus.R.T} (ht : h * Q.fullMark z * h⁻¹ = Q.fullMark t) :
    Q.fullMark (z * d * t⁻¹) = Q.fullMark z * x * g * (Q.fullMark z * x)⁻¹ * h⁻¹ := by
  erw [map_mul, map_mul, map_inv Q.fullMark t, hd, ← ht]
  exact conjugate_change _ _ _ _

omit [IsTopologicalGroup W] [BaireSpace W] in
private theorem weil_change (z : Points A'.E.torus.R.T) {w : W} {u : Points A'.E.torus.R.T}
    (hu : Q.IsWeilDifference U x w u) :
    Q.IsWeilDifference U (Q.fullMark z * x) w
      (z * u * (action A'.E.torus.R.T (Q.projection w) z)⁻¹) := by
  obtain ⟨g,h,hg,hh,hact,he⟩ := hu
  exact ⟨g,h,hg,hh,hact,Q.full_change he (hact z)⟩

/-- At a fixed geometric marking the class is independent of the matrix
alignment and of the choice of lifts over each Weil element. -/
theorem obstruction_eq (hQ : Q.AmbientMarking) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w))
    {y : ComplexGL B.n} (hy : y ∈ B.dual) (hb : P.Aligns Q e y)
    {d' : Points A'.E.torus.R.T} {u' : W → Points A'.E.torus.R.T}
    (hd' : Q.fullMark d' = y * U.s * y⁻¹ * V.s⁻¹) (hu' : ∀ w, Q.IsWeilDifference U y w (u' w)) :
    P.obstruction Q hQ hx ha hd hu = P.obstruction Q hQ hy hb hd' hu' := by
  obtain ⟨z,hz⟩ : ∃ z : Points A'.E.torus.R.T, Q.fullMark z = y * x⁻¹ :=
    (P.aligns_iff_full Q hQ hx ha).mp ⟨hy,hb⟩
  have he : Q.fullMark z * x = y := by rw [hz]; group
  subst y
  unfold obstruction
  apply classOf_eq _ _ _ _ (y := (pull A'.E.torus.image z)⁻¹)
  refine Eq.trans ?_ (relativePair_change Q.projection A'.E.torus z d u)
  apply Prod.ext
  · funext w
    exact P.restrict_unique Q hQ hb (hu' w) (Q.weil_change z (hu w))
  · have h : d' = z * d * (pull A'.E.torus.twistT.hom z)⁻¹ :=
      (Q.ambient.model.isDual A'.E.torus.choice).1
        (hd'.trans (Q.full_change hd (hQ.twist z)).symm)
    exact congrArg (fun t => (pull A'.E.torus.R.r t)⁻¹) h

variable (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
  (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
  (hp : P.projection = Q.projection)
  {C : A.I.Space ≃ₜ* A'.I.Space} (hc : A.I.Transports A'.I (markPoints e) C)

include hP agree hp hc in
private theorem common_class (hQ : Q.AmbientMarking) :
    ∃ c : TorusDual.H1 Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v),
      ∀ (x : ComplexGL B.n) (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
        (d : Points A'.E.torus.R.T) (u : W → Points A'.E.torus.R.T)
        (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)),
        c = P.obstruction Q hQ hx ha hd hu := by
  obtain ⟨a⟩ := hc.2.1
  obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree a
  obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
  exact ⟨P.obstruction Q hQ hx ha hd hu,fun _ hy hb _ _ hd' hu' =>
    P.obstruction_eq Q hQ hx ha hd hu hy hb hd' hu'⟩

/-- The common class at a geometric transport, with no choice of
alignment or of Weil representatives in its arguments. -/
def markedClass (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) (hc : A.I.Transports A'.I (markPoints e) C) :
    TorusDual.H1 Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) :=
  (P.common_class Q hP agree hp hc hQ).choose

theorem markedClass_eq (hx : x ∈ B.dual) (ha : P.Aligns Q e x)
    {d : Points A'.E.torus.R.T} {u : W → Points A'.E.torus.R.T}
    (hd : Q.fullMark d = x * U.s * x⁻¹ * V.s⁻¹) (hu : ∀ w, Q.IsWeilDifference U x w (u w)) :
    P.markedClass Q hP hQ agree hp hc = P.obstruction Q hQ hx ha hd hu :=
  (P.common_class Q hP agree hp hc hQ).choose_spec x hx ha d u hd hu

theorem sectionMatch_iff_markedClass :
    P.SectionMatch Q e ↔ P.markedClass Q hP hQ agree hp hc = 1 := by
  obtain ⟨a⟩ := hc.2.1
  obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree a
  obtain ⟨d,u,hd,hu⟩ := P.representatives Q hQ hp hc.1 hx ha
  rw [P.markedClass_eq Q hP hQ agree hp hc hx ha hd hu]
  exact P.sectionMatch_iff_obstruction Q hQ hx ha hd hu

theorem characterComparison_iff_markedClass (ht : A.I.Functorial A'.I) :
    P.CharacterComparison Q ↔
      ∀ (e : A.Mark ≅ A'.Mark) C (hc : A.I.Transports A'.I (markPoints e) C),
        ((∀ z, A'.D.character (C z) = A.D.character z) ↔
          P.markedClass Q hP hQ agree hp hc = 1) := by
  rw [P.characterComparison_iff Q hP hQ agree hp ht]
  constructor
  · intro h e C hc
    obtain ⟨a⟩ := hc.2.1
    obtain ⟨x,hx,ha⟩ := P.aligns_of_lift Q hP hQ agree a
    rw [← P.sectionMatch_iff_markedClass Q hP hQ agree hp hc,
      P.sectionMatch_iff_correction Q hQ hx ha]
    exact h e C hc x hx ha
  · intro h e C hc x hx ha
    rw [← P.sectionMatch_iff_correction Q hQ hx ha,
      P.sectionMatch_iff_markedClass Q hP hQ agree hp hc]
    exact h e C hc

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
