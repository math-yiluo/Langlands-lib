import Langlands.Stabilization.TwistedElliptic.MatrixFactor
import Langlands.Stabilization.TwistedElliptic.TorusTranslate
import Langlands.Stabilization.StandardModel.MatrixTorusScheme

/-! # Changing the marked twist and Weil lifts by a total cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter StandardModel Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

open private galois_lift ratio_mark from Langlands.Stabilization.TwistedElliptic.MarkedWeil

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W] {A : EllipticEndoscopy L}
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z)

/-- A lift of a Weil element in the original datum acting by Galois on the marking. -/
def normalLift (w : W) : ComplexGL B.n := (galois_lift P w).choose

theorem normalLift_spec (w : W) :
    P.target.LiftsAction A.markedChoice w (P.projection w) (P.normalLift w) :=
  (galois_lift P w).choose_spec

theorem normalLift_action (hP : P.AmbientMarking) (w : W) (t : Points A.E.torus.R.T) :
    P.normalLift w * P.fullMark t * (P.normalLift w)⁻¹ =
      P.fullMark (action A.E.torus.R.T (P.projection w) t) :=
  P.full_action hP (P.normalLift_spec w) t

theorem normalLift_product (hP : P.AmbientMarking) (w v : W) :
    P.normalLift w * P.normalLift v * (P.normalLift (w*v))⁻¹ ∈ P.mark.range := by
  refine ratio_mark P hP (U.group.mul_mem (P.normalLift_spec w).1 (P.normalLift_spec v).1)
    (P.normalLift_spec (w*v)).1 ?_ (P.full_action hP (P.normalLift_spec (w*v)))
  intro t
  rw [map_mul, PairLift.act_mul, ← P.full_action hP (P.normalLift_spec w),
    ← P.full_action hP (P.normalLift_spec v)]
  group

/-- Twisted semisimple element obtained by translating the given datum. -/
def translatedS : ComplexGL B.n := P.fullMark M.d * U.s

/-- These lifts are defined pointwise, with no choice of continuous section. -/
def translatedWeil (w : W) : ComplexGL B.n := P.fullMark (M.u w) * P.normalLift w

/-- The new central cocycle is the old one multiplied by the factor. -/
def translatedCocycle (w : W) : ComplexGL B.n :=
  P.ambient.matrixFactor (B := B.toMatrixLGroup) A.E.torus M w * U.cocycle w

/-- Connected centralizer after changing the twisted element. -/
def translatedH : Subgroup (ComplexGL B.n) :=
  neutral (B.dual ⊓ Subgroup.centralizer {P.translatedS M})

private theorem torus_mem (t : Points A.E.torus.R.T) : P.fullMark t ∈ B.dual := by
  have h := (P.ambient.model.isDual A.E.torus.choice).2.1
  rw [P.ambient.dual_eq] at h
  exact h ⟨t,rfl⟩

theorem translatedS_mem : P.translatedS M * B.twist⁻¹ ∈ B.dual := by
  rw [translatedS,mul_assoc]
  exact B.dual.mul_mem (P.torus_mem _) U.s_mem

theorem translatedS_semisimple (hP : P.AmbientMarking) :
    Module.End.IsSemisimple (Matrix.toLin' (P.translatedS M).val) := by
  let J : A.E.torus.MatrixTwist B.n :=
    ⟨P.fullMark, (P.ambient.model.isDual A.E.torus.choice).1,
      (P.ambient.model.isDual A.E.torus.choice).2.2.1, U.s, hP.twist⟩
  exact J.translate_semisimple M.d U.semisimple

theorem translatedWeil_mem (w : W) : (P.translatedWeil M w,w) ∈ B.group := by
  have h := B.group.mul_mem (show (P.fullMark (M.u w),(1 : W)) ∈ B.group from P.torus_mem _)
    (U.le (P.normalLift_spec w).1)
  simp only [Prod.mk_mul_mk,one_mul] at h
  exact h

theorem mark_le_translatedH (hP : P.AmbientMarking) : P.mark.range ≤ P.translatedH M := by
  have hc := MatrixClosure.isConnected_of_isMatrixTorus P.maximal.1
  intro y hy
  change y ∈ (P.translatedH M : Set _)
  rw [translatedH, Delta.neutral_eq]
  refine hc.isPreconnected.subset_connectedComponentIn P.mark.range.one_mem ?_ hy
  rintro _ ⟨t,rfl⟩
  have ht := P.maximal.2.1 (show P.mark t ∈ P.mark.range from ⟨t,rfl⟩)
  change P.mark t ∈ {g | MonoidHom.inl (ComplexGL B.n) W g ∈ U.group} at ht
  rw [U.dual_eq] at ht
  obtain ⟨hd,hs⟩ := connectedComponentIn_subset _ _ ht
  refine ⟨hd, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ rfl
  have hcomm : P.fullMark M.d * P.mark t = P.mark t * P.fullMark M.d := by
    rw [hP.norm]
    let j : Points A.E.torus.R.T →* ComplexGL B.n := P.fullMark
    exact ((Commute.all M.d (pull A.E.torus.norm t)).map j).eq
  rw [translatedS, mul_assoc, hs, ← mul_assoc, hcomm, mul_assoc]

private theorem defect {G : Type*} [Group G] (a b c g h k : G)
    (hc : Commute c (g * h * k⁻¹)) :
    a * g * (b * h) * (c * k)⁻¹ = (a * (g * b * g⁻¹) * c⁻¹) * (g * h * k⁻¹) := by
  rw [mul_assoc (a * (g * b * g⁻¹)) c⁻¹,hc.inv_left.eq]
  group

theorem translatedWeil_product (hP : P.AmbientMarking) (w v : W) :
    P.translatedWeil M w * P.translatedWeil M v * (P.translatedWeil M (w*v))⁻¹ ∈ P.mark.range := by
  let j : Points A.E.torus.R.T →* ComplexGL B.n := P.fullMark
  have comm (t : Points A.E.torus.R.T) : Commute (j t)
      (P.normalLift w * P.normalLift v * (P.normalLift (w*v))⁻¹) := by
    obtain ⟨a,ha⟩ := P.normalLift_product hP w v
    rw [← ha, hP.norm]
    exact (Commute.all t _).map j
  obtain ⟨a,ha⟩ := M.product w v
  have he := congrArg j ha
  rw [map_mul, map_mul, map_inv j (M.u (w*v))] at he
  have hw : j (action A.E.torus.R.T (P.projection w) (M.u v)) =
      P.normalLift w * j (M.u v) * (P.normalLift w)⁻¹ := (P.normalLift_action hP w _).symm
  rw [hw] at he
  change j (M.u w) * P.normalLift w * (j (M.u v) * P.normalLift v) *
    (j (M.u (w*v)) * P.normalLift (w*v))⁻¹ ∈ P.mark.range
  rw [defect _ _ _ _ _ _ (comm (M.u (w*v))), ← he]
  exact P.mark.range.mul_mem ⟨a,hP.norm a⟩ (P.normalLift_product hP w v)

private theorem product_cocycle {G : Type*} [Group G] (a b c d g : G)
    (h : g * b * g⁻¹ * c = c * (g * b * g⁻¹)) :
    a * (g * b * g⁻¹) * (c * (g * d * g⁻¹)) = a * c * (g * (b * d) * g⁻¹) := by
  rw [← mul_assoc, mul_assoc a _ c, h]
  group

theorem translatedCocycle_crossed : IsCocycle B.toMatrixLGroup (P.translatedCocycle M) := by
  have h := P.ambient.isCocycle_matrixFactor (B := B.toMatrixLGroup) A.E.torus M P.continuous
  refine ⟨h.1.mul U.isCocycle.1, fun w => (center B.toMatrixLGroup).mul_mem
    (h.2.1 w) (U.isCocycle.2.1 w), fun x hx w => ?_⟩
  unfold translatedCocycle
  rw [h.2.2 x hx w,U.isCocycle.2.2 x hx w]
  apply product_cocycle
  apply Subgroup.mem_centralizer_iff.mp (U.isCocycle.2.1 x.2).2
  unfold MatrixRealization.matrixFactor
  rw [P.ambient.conjugate_center (B := B.toMatrixLGroup) A.E.torus _ (M.central w) x hx]
  exact P.torus_mem _

private theorem intertwine {G : Type*} [Group G] {d s u g a f : G}
    (hg : s * g * s⁻¹ = a * g)
    (hd : d * (s * u * s⁻¹) = f * (u * (g * d * g⁻¹)))
    (ha : u * (g * d * g⁻¹) * a = a * (u * (g * d * g⁻¹))) :
    d * s * (u * g) = f * a * (u * g) * (d * s) := by
  calc
    _ = d * (s * u * s⁻¹) * (s * g * s⁻¹) * s := by group
    _ = _ := by rw [hd,hg,← mul_assoc, mul_assoc f _ a, ha]; group

theorem translated_intertwines (hP : P.AmbientMarking) (w : W) :
    P.translatedS M * P.translatedWeil M w =
      P.translatedCocycle M w * P.translatedWeil M w * P.translatedS M := by
  have ht : P.fullMark (pull A.E.torus.twistT.hom (M.u w)) =
      U.s * P.fullMark (M.u w) * U.s⁻¹ := (hP.twist _).symm
  have hw := P.normalLift_action hP w M.d
  have hc := congrArg P.fullMark (M.commutator w)
  simp only [map_mul] at hc
  erw [ht,← hw] at hc
  refine intertwine (d := P.fullMark M.d) (s := U.s) (u := P.fullMark (M.u w))
    (g := P.normalLift w) (a := U.cocycle w) (f := P.fullMark (M.factor w))
    (congrArg Prod.fst (U.conj _ (P.normalLift_spec w).1)) hc ?_
  apply Subgroup.mem_centralizer_iff.mp (U.isCocycle.2.1 w).2
  rw [hw]
  exact B.dual.mul_mem (P.torus_mem _) (P.torus_mem _)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
