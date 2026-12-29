import Langlands.Stabilization.TwistedElliptic.TranslationChange

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F} {W : Type*} [Group W] [TopologicalSpace W]

namespace TorusDual

variable (p : W →* Gal(AlgebraicClosure F/F)) (T : EndoscopicTorus L)
  (z : cycles p (T.R.r ≫ T.R.v))

/-- A continuous crossed lift of the Weil coordinate, with no restriction on the vertex. -/
structure WeilLift where
  a : W → Points T.R.T
  restrict : ∀ w, pull T.image (a w) = z.val.1 w
  regular : ∀ x, Continuous fun w => a w x
  crossed : ∀ w v, a (w*v) = a w * action T.R.T (p w) (a v)

/-- An equivariant retraction on integral lattices provides a crossed lift
for every total cocycle. -/
def WeilLift.ofRetraction (r : Lattice T.R.T →* Lattice T.R.V)
    (hr : ∀ y, r (push T.image y) = y)
    (hσ : ∀ w x, r (rightAction p T.R.T w x) = rightAction p T.R.V w (r x)) :
    WeilLift p T z where
  a w := (z.val.1 w).comp r
  restrict w := MonoidHom.ext fun y => DFunLike.congr_arg (z.val.1 w) (hr y)
  regular x := z.property.1 (r x)
  crossed w v := by
    have h : z.val.1 (w*v) = z.val.1 w * action T.R.V (p w) (z.val.1 v) := z.property.2.1 w v
    refine MonoidHom.ext fun x => ?_
    change z.val.1 (w*v) (r x) = z.val.1 w (r x) * z.val.1 v (r (rightAction p T.R.T w x))
    rw [h,hσ]
    rfl

end TorusDual

namespace MatrixPairing

open private lift_iff from Langlands.Stabilization.TwistedElliptic.MarkedBoundary
open private coordinates_continuous from Langlands.Stabilization.TwistedElliptic.MarkedContinuity

variable [NumberField F] {A : EllipticEndoscopy L} {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} (P : MatrixPairing A.E.torus A.M.group U)
  {z : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)} (M : FullLift P.projection A.E.torus z)

local notation "T₀" => A.E.torus
local notation "C₀" => MatrixSection.c (MatrixSection.ofDatum U)

private theorem base_discrepancy (ht : U.dual = P.mark.range) (w : W) :
    C₀ w * (P.normalLift w)⁻¹ ∈ P.mark.range := by
  rw [← ht,← lift_iff (P.normalLift_spec w).1]
  have h := (MatrixSection.ofDatum U).lift_mem w
  rw [show (MatrixSection.ofDatum U).extension = U.group from
    MatrixSection.extension_ofSplitting U _ _ _] at h
  exact h

private theorem base_action (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (w : W) (x : Points (T₀).R.T) :
    C₀ w * P.fullMark x * (C₀ w)⁻¹ = P.fullMark (action (T₀).R.T (P.projection w) x) := by
  have hc : P.fullMark (action (T₀).R.T (P.projection w) x) ∈
      B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) := by
    rw [hP.centralizer]
    exact ⟨_,rfl⟩
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ (P.base_discrepancy ht w)
  rw [← P.normalLift_action hP] at he ⊢
  apply mul_right_cancel (b := C₀ w * (P.normalLift w)⁻¹)
  rw [← he]
  group

private theorem toral_product (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (w v : W) (x y : Points (T₀).R.T) :
    P.fullMark (x * action (T₀).R.T (P.projection w) y) * C₀ (w*v) =
      P.fullMark x * C₀ w * (P.fullMark y * C₀ v) := by
  rw [map_mul,← P.base_action hP ht w y,map_mul]
  group

private theorem toral_coset (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (w : W) {x : Points (T₀).R.T} (hx : pull (T₀).image x = z.val.1 w) :
    P.fullMark x * C₀ w * (P.translatedWeil M w)⁻¹ ∈ P.mark.range := by
  let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
  obtain ⟨q,hq⟩ := (restrict_eq_iff (T₀) x (M.u w)).mp (hx.trans (M.weil w).symm)
  have hm : j (x * (M.u w)⁻¹) ∈ P.mark.range := ⟨q,(hP.norm q).trans (congrArg j hq)⟩
  have hb := P.base_discrepancy ht w
  have hf : j x ∈ B.dual ⊓ Subgroup.centralizer (P.mark.range : Set _) := by
    rw [hP.centralizer]
    exact ⟨_,rfl⟩
  have he := Subgroup.mem_centralizer_iff.mp hf.2 _ hb
  rw [map_mul,map_inv j (M.u w)] at hm
  change j x * C₀ w * (j (M.u w) * P.normalLift w)⁻¹ ∈ _
  rw [mul_inv_rev,← mul_assoc,mul_assoc (j x),← he,mul_assoc]
  exact P.mark.range.mul_mem hb hm

/-- For a toral starting datum a crossed lift yields a section even when the
translated connected centralizer is larger than the marking. -/
def toralSection (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (a : WeilLift P.projection T₀ z) : P.TranslationSection M where
  c := {
    toMonoidHom := MonoidHom.mk' (fun w => P.fullMark (a.a w) * C₀ w) fun w v => by
      rw [a.crossed]
      exact P.toral_product hP ht w v _ _
    continuous_toFun := (P.ambient.continuous_embed (B := B.toMatrixLGroup) T₀ a.a a.regular).mul
      (C₀).continuous }
  correct w := P.mark_le_translatedH M hP (P.toral_coset M hP ht w (a.restrict w))

private theorem lift_coordinate (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (hn : P.translatedH M = P.mark.range) (D : P.TranslationSection M) (w : W) :
    ∃ x : Points (T₀).R.T, pull (T₀).image x = z.val.1 w ∧ P.fullMark x * C₀ w = D.c w := by
  have h := D.correct w
  rw [hn] at h
  obtain ⟨q,hq⟩ := h
  obtain ⟨r,hr⟩ := P.base_discrepancy ht w
  let j : Points (T₀).R.T →* ComplexGL B.n := P.fullMark
  let v := pull (T₀).norm q
  let u := pull (T₀).norm r
  have hv : pull (T₀).image v = 1 := (norm_iff (T₀) v).mp ⟨q,rfl⟩
  have hu : pull (T₀).image u = 1 := (norm_iff (T₀) u).mp ⟨r,rfl⟩
  refine ⟨v * M.u w * u⁻¹,?_,?_⟩
  · rw [map_mul,map_mul,map_inv (pull (T₀).image) u,hv,hu,M.weil,
      inv_one (G := Points (T₀).R.V),one_mul (z.val.1 w),mul_one (z.val.1 w)]
  · have he : j v = D.c w * (j (M.u w) * P.normalLift w)⁻¹ := (hP.norm q).symm.trans hq
    have hf : j u = C₀ w * (P.normalLift w)⁻¹ := (hP.norm r).symm.trans hr
    change j (v * M.u w * u⁻¹) * C₀ w = _
    rw [map_mul,map_mul,map_inv j u,he,hf]
    group

/-- When both connected groups equal the marking, comparing continuous
sections recovers a continuous crossed lift of the prescribed Weil coordinate. -/
def weilLiftOfSection (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (hn : P.translatedH M = P.mark.range) (D : P.TranslationSection M) :
    WeilLift P.projection T₀ z := by
  choose a ha he using P.lift_coordinate M hP ht hn D
  refine ⟨a,ha,fun x => ?_,fun w v => ?_⟩
  · obtain ⟨p,w,hp⟩ := (P.ambient.model.isDual (T₀).choice).2.2.1
    have h : Continuous fun y => P.fullMark (a y) := by
      refine (D.c.continuous.mul (C₀).continuous.inv).congr fun y => ?_
      exact (eq_mul_inv_of_mul_eq (he y)).symm
    exact coordinates_continuous (P.ambient.model.isDual (T₀).choice).1 p w hp a h x.toAdd
  · apply (P.ambient.model.isDual (T₀).choice).1
    apply mul_right_cancel (b := C₀ (w*v))
    rw [P.toral_product hP ht,he,he,he,map_mul]

theorem toralSection_iff (hP : P.AmbientMarking) (ht : U.dual = P.mark.range)
    (hn : P.translatedH M = P.mark.range) :
    Nonempty (P.TranslationSection M) ↔ Nonempty (WeilLift P.projection T₀ z) :=
  ⟨Nonempty.map (P.weilLiftOfSection M hP ht hn),Nonempty.map (P.toralSection M hP ht)⟩

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
