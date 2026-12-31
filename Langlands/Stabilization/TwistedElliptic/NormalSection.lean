import Langlands.Stabilization.TwistedElliptic.ToralSection

/-! # Translating sections with discrepancy in the marked torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient
open private base_discrepancy from Langlands.Stabilization.TwistedElliptic.ToralSection
open private ratio_mark from Langlands.Stabilization.TwistedElliptic.MarkedWeil

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W] {A : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)} (M : FullLift P.projection A.E.torus z)

local notation "T₀" => A.E.torus

/-- A continuous splitting with prescribed cosets modulo the marked torus. -/
@[ext] structure SectionOver (u : W → Points (T₀).R.T) where
  c : W →ₜ* ComplexGL B.n
  correct : ∀ w, c w * (P.fullMark (u w) * P.normalLift w)⁻¹ ∈ P.mark.range

/-- The prescribed cosets of the unmodified Galois lifts. -/
abbrev NormalSection := P.SectionOver 1

/-- The datum's own splitting suffices if its dual group is the marked torus. -/
def normalSectionOfToral (ht : U.dual = P.mark.range) : P.NormalSection where
  c := (MatrixSection.ofDatum U).c
  correct w := by
    rw [Pi.one_apply, map_one, one_mul]
    exact base_discrepancy P ht w

/-- A splitting acting on the full marking by the prescribed Galois action
has the required cosets. -/
def normalSectionOfAction (hP : P.AmbientMarking) (c : W →ₜ* ComplexGL B.n)
    (hc : ∀ w, (c w,w) ∈ U.group)
    (ha : ∀ w x, c w * P.fullMark x * (c w)⁻¹ =
      P.fullMark (action (T₀).R.T (P.projection w) x)) : P.NormalSection where
  c := c
  correct w := by
    rw [Pi.one_apply, map_one, one_mul]
    exact ratio_mark P hP (hc w) (P.normalLift_spec w).1 (ha w) (P.normalLift_action hP w)

namespace SectionOver

variable {P} {u v : W → Points A.E.torus.R.T} (D : P.SectionOver u) (hP : P.AmbientMarking)

include hP in
private theorem ratio (w : W) : D.c w * (P.normalLift w)⁻¹ ∈ P.fullMark.range := by
  obtain ⟨t,ht⟩ := D.correct w
  refine ⟨pull (T₀).norm t * u w,?_⟩
  rw [map_mul]
  have h : P.fullMark (pull (T₀).norm t) = D.c w * (P.fullMark (u w) * P.normalLift w)⁻¹ :=
    (hP.norm t).symm.trans ht
  rw [h]
  group

include hP in
theorem conjugate (w : W) (x : Points (T₀).R.T) :
    D.c w * P.fullMark x * (D.c w)⁻¹ = P.fullMark (action (T₀).R.T (P.projection w) x) := by
  obtain ⟨t,ht⟩ := D.ratio hP w
  have he : D.c w = P.fullMark t * P.normalLift w := by rw [ht,inv_mul_cancel_right]
  calc
    _ = P.fullMark t * (P.normalLift w * P.fullMark x * (P.normalLift w)⁻¹) *
        (P.fullMark t)⁻¹ := by rw [he]; group
    _ = _ := by
      rw [P.normalLift_action hP, ← map_inv P.fullMark t, ← map_mul, ← map_mul,
        mul_comm t, mul_inv_cancel_right _ t]

/-- Multiply a section by a continuous crossed homomorphism on the full
marking. Only the restriction of the resulting multiplier matters. -/
def shift (a : W → Points (T₀).R.T) (hc : ∀ x, Continuous fun w => a w x)
    (ha : ∀ w s, a (w*s) = a w * action (T₀).R.T (P.projection w) (a s))
    (he : ∀ w, pull (T₀).image (a w * u w) = pull (T₀).image (v w)) :
    P.SectionOver v where
  c := {
    toMonoidHom := MonoidHom.mk' (fun w => P.fullMark (a w) * D.c w) fun w s => by
      rw [ha, map_mul, ← D.conjugate hP w (a s), map_mul]
      group
    continuous_toFun := (P.ambient.continuous_embed (B := B.toMatrixLGroup) T₀ a hc).mul
      D.c.continuous }
  correct w := by
    obtain ⟨t,ht⟩ := (restrict_eq_iff (T₀) _ _).mp (he w)
    let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
    have hm : j (a w * u w * (v w)⁻¹) ∈ P.mark.range :=
      ⟨t,(hP.norm t).trans (congrArg P.fullMark ht)⟩
    have hj : j (a w) ∈ B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) := by
      rw [hP.centralizer]
      exact ⟨_,rfl⟩
    have hcomm := Subgroup.mem_centralizer_iff.mp hj.2 _ (D.correct w)
    have h := P.mark.range.mul_mem (D.correct w) hm
    rw [map_mul j, map_mul j, map_inv j (v w), mul_assoc (j (a w)),
      ← mul_assoc, hcomm] at h
    change j (a w) * D.c w * (j (v w) * P.normalLift w)⁻¹ ∈ _
    change j (a w) * (D.c w * (j (u w) * P.normalLift w)⁻¹) *
      (j (u w) * (j (v w))⁻¹) ∈ _ at h
    convert h using 1
    group

end SectionOver

/-- Adding a crossed lift is reversible even when the translated dual is larger
than the marking. Both sides use the marked torus for the discrepancy. -/
def sectionEquiv (hP : P.AmbientMarking) (a : WeilLift P.projection T₀ z) :
    P.NormalSection ≃ P.SectionOver M.u where
  toFun D := D.shift hP a.a a.regular a.crossed fun w => by
    rw [Pi.one_apply,mul_one (a.a w),a.restrict w,M.weil w]
  invFun D := D.shift hP (fun w => (a.a w)⁻¹) (fun x => (a.regular x).inv) (by
    intro w s
    rw [a.crossed w s, mul_inv_rev (a.a w) (action (T₀).R.T (P.projection w) (a.a s)),
      map_inv (action (T₀).R.T (P.projection w)) (a.a s)]
    exact mul_comm _ ((a.a w)⁻¹)) fun w => by
      rw [map_mul (pull (T₀).image),map_inv (pull (T₀).image) (a.a w),a.restrict w,M.weil w,
        inv_mul_cancel,Pi.one_apply,map_one]
  left_inv D := by
    apply SectionOver.ext
    apply ContinuousMonoidHom.ext
    intro w
    let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
    change j ((a.a w)⁻¹) * (j (a.a w) * D.c w) = D.c w
    rw [map_inv j (a.a w),inv_mul_cancel_left]
  right_inv D := by
    apply SectionOver.ext
    apply ContinuousMonoidHom.ext
    intro w
    let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
    change j (a.a w) * (j ((a.a w)⁻¹) * D.c w) = D.c w
    rw [map_inv j (a.a w),mul_inv_cancel_left]

/-- Restrict the discrepancy condition to the marked torus before enlarging
the target to the translated neutral centralizer. -/
def sectionOfNormal (hP : P.AmbientMarking) (a : WeilLift P.projection T₀ z)
    (D : P.NormalSection) : P.TranslationSection M where
  c := (P.sectionEquiv M hP a D).c
  correct w := P.mark_le_translatedH M hP ((P.sectionEquiv M hP a D).correct w)

theorem translationSection_iff_normal (hP : P.AmbientMarking) (a : WeilLift P.projection T₀ z)
    (ht : P.translatedH M = P.mark.range) :
    Nonempty (P.TranslationSection M) ↔ Nonempty P.NormalSection := by
  constructor
  · rintro ⟨D⟩
    refine ⟨(P.sectionEquiv M hP a).symm ⟨D.c,fun w => ?_⟩⟩
    rw [← ht]
    exact D.correct w
  · exact Nonempty.map (P.sectionOfNormal M hP a)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
