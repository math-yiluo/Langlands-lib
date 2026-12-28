import Langlands.Stabilization.TwistedElliptic.AmbientClass

/-! # The central factor as a matrix cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixRealization

open GroupScheme AlgebraicFundamentalGroup Elliptic Elliptic.GaloisTransfer
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter TorusDual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] {p : W →* Gal F}
  {B : MatrixLGroup W} (R : MatrixRealization p L.group B.group) (T : EndoscopicTorus L)

theorem mem_center (t : Points T.R.T) (ht : pull T.R.r t = 1) :
    R.model.embed T.choice t ∈ center B :=
  (R.central L.quasiSplit.isConnectedReductive T.choice _).mpr ⟨t,(sc_iff T t).mpr ht,rfl⟩

/-- On the centre every matrix over a Weil element has the prescribed action. -/
theorem conjugate_center (t : Points T.R.T) (ht : pull T.R.r t = 1)
    (x : ComplexGL B.n × W) (hx : x ∈ B.group) :
    x.1 * R.model.embed T.choice t * x.1⁻¹ = R.model.embed T.choice (action T.R.T (p x.2) t) := by
  obtain ⟨g,hg,he⟩ := R.outer x hx
  rw [he _ (R.mem_center T t ht).1]
  exact conj_eq_of_lift T.choice R.extension (kernel B.group)
    (fun _ hb _ hb' h => by
      rw [show kernel B.group = _ from R.dual_eq.symm]
      exact inv_mul_mem_dual_of_mem (L := ⟨B.n, R.extension, R.connected⟩) hb hb' h)
    (R.model.isDual T.choice).2.2.2.2.2
    (fun z hz y hy => Subgroup.mem_centralizer_iff.mp
      ((R.central L.quasiSplit.isConnectedReductive T.choice _).mpr ⟨z,hz,rfl⟩).2 y hy)
    (g,p x.2) hg t ((sc_iff T t).mpr ht)

omit [NumberField F] in
theorem continuous_embed {Y : Type*} [TopologicalSpace Y] (u : Y → Points T.R.T)
    (hu : ∀ x, Continuous fun y => u y x) : Continuous fun y => R.model.embed T.choice (u y) := by
  obtain ⟨q,wt,hq⟩ := (R.model.isDual T.choice).2.2.1
  have hd : Continuous fun y => diagUnit (fun i => u y (ofAdd (wt i))) :=
    continuous_diagUnit.comp (continuous_pi fun i => hu (ofAdd (wt i)))
  refine ((continuous_const (y := q⁻¹) |>.mul hd).mul (continuous_const (y := q))).congr ?_
  intro y
  have he : diagUnit (fun i => u y (ofAdd (wt i))) = q * R.model.embed T.choice (u y) * q⁻¹ :=
    Units.ext (hq (u y)).symm
  change q⁻¹ * diagUnit _ * q = _
  rw [he]
  group

variable [TopologicalSpace W] {z z' : cycles p (T.R.r ≫ T.R.v)} (M : FullLift p T z) (N : FullLift p T z')
  (hp : Continuous p)

/-- The central factor in the matrix model of the ambient L-group. -/
def matrixFactor (w : W) : ComplexGL B.n := R.model.embed T.choice (M.factor w)

include hp in
theorem isCocycle_matrixFactor : IsCocycle B (R.matrixFactor T M) := by
  refine ⟨R.continuous_embed T M.factor (M.continuous_factor hp),
    fun w => R.mem_center T _ (M.central w), fun x hx w => ?_⟩
  unfold matrixFactor
  rw [M.factor_cocycle, map_mul, R.conjugate_center T _ (M.central w) x hx]

private theorem embed_change (t : Points T.R.T) (ht : pull T.R.r t = 1)
    (x : ComplexGL B.n × W) (hx : x ∈ B.group) :
    R.model.embed T.choice (M.factor x.2 * (t * (action T.R.T (p x.2) t)⁻¹)) =
      R.matrixFactor T M x.2 * (R.model.embed T.choice t *
        (x.1 * (R.model.embed T.choice t)⁻¹ * x.1⁻¹)) := by
  let j : Points T.R.T →* ComplexGL B.n := R.model.embed T.choice
  have e : j (action T.R.T (p x.2) t) = x.1 * j t * x.1⁻¹ :=
    (R.conjugate_center T t ht x hx).symm
  change j (M.factor x.2 * (t * (action T.R.T (p x.2) t)⁻¹)) =
    j (M.factor x.2) * (j t * (x.1 * (j t)⁻¹ * x.1⁻¹))
  rw [map_mul, map_mul, map_inv j (action T.R.T (p x.2) t), e,
    mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc x.1]

include hp in
theorem cohomologous_matrixFactor
    (he : ambientClass p T (classOf p (T.R.r ≫ T.R.v) z) =
      ambientClass p T (classOf p (T.R.r ≫ T.R.v) z')) :
    Cohomologous B (R.matrixFactor T M) (R.matrixFactor T N) := by
  obtain ⟨t,ht,hw⟩ := (M.ambientClass_eq_iff N hp).mp he
  refine ⟨_,R.mem_center T t ht,fun x hx => ?_⟩
  exact (congrArg (R.model.embed T.choice) (hw x.2)).trans (R.embed_change T M t ht x hx)

include hp in
/-- When the extension projects onto the Weil group, matrix cohomology detects
precisely equality of the two restrictions to the ambient complex. -/
theorem cohomologous_matrixFactor_iff (hs : ∀ w, ∃ g, (g,w) ∈ B.group) :
    Cohomologous B (R.matrixFactor T M) (R.matrixFactor T N) ↔
    ambientClass p T (classOf p (T.R.r ≫ T.R.v) z) =
      ambientClass p T (classOf p (T.R.r ≫ T.R.v) z') := by
  refine ⟨?_,R.cohomologous_matrixFactor T M N hp⟩
  rintro ⟨a,ha,he⟩
  obtain ⟨t,ht,rfl⟩ := (R.central L.quasiSplit.isConnectedReductive T.choice a).mp ha
  have ht' := (sc_iff T t).mp ht
  apply (M.ambientClass_eq_iff N hp).mpr
  refine ⟨t,ht',fun w => ?_⟩
  obtain ⟨g,hg⟩ := hs w
  apply (R.model.isDual T.choice).1
  exact (he (g,w) hg).trans (R.embed_change T M t ht' (g,w) hg).symm

end Langlands.Stabilization.TwistedElliptic.MatrixRealization
