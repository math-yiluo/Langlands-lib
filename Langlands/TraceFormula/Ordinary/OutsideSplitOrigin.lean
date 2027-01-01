import Langlands.TraceFormula.Ordinary.OutsideSplitForward
import Langlands.TraceFormula.Ordinary.DiagonalSections

/-! # Normalization on the test block and the zero-dimensional ray -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

open MeasureTheory Filter Langlands.GMFamily InnerProductSpace
open scoped Classical InnerProductSpace Topology
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting
open OutsideSplitting BlockWeight

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace X] [NormedAddCommGroup Y]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H}
  {J : X → Type} [∀ x, NormedAddCommGroup (J x)] [∀ x, InnerProductSpace ℂ (J x)]
  {a : Submodule ℝ E} {p : X → Y} {R P : Finset E} {U : Submodule ℝ E} {b : AdaptedBasis V}
  {e : ∀ x, J x ≃ₗᵢ[ℂ] H} {T : ∀ x, Operators a (J x)}

theorem ShiftRatios.fixed_at_zero (s : ShiftRatios P) (Q : Finset E) : s.fixed a Q 0 = 1 := by
  unfold fixed rootProduct
  refine Finset.prod_eq_one fun α hα => ?_
  obtain ⟨_, hp, _, hn⟩ := s.regular α hα
  split <;> simp [density, hp, hn]

namespace ForwardRays

variable (B : ForwardRays p R U b e T)

include B in
/-- On the test block every chamber operator is normalized at the origin. -/
theorem origin (x : X) (hx : x ∈ B.keep) (Q : Finset E) (hQ : Q ∈ parabolics R a)
    (j : b.Index) (hj : j ∈ b.block) : T x Q 0 (b.pull (e x) j) = b.pull (e x) j := by
  let A := B.blocks j hj Q hQ
  have h := (A.action x hx).self_of_nhds
  rw [zero_smul, show extendParam U a 0 = 0 from map_zero (extendParamL U a), ShiftRatios.fixed_at_zero, one_smul] at h
  apply (e x).injective
  rw [A.injective x hx h, AdaptedBasis.pull_apply, LinearIsometryEquiv.apply_symm_apply]

private theorem bot_step (r : ChamberRay R (⊥ : Submodule ℝ E)) (t : ℝ) :
    extendParam ⊥ a (t • r.dir) = 0 := by
  have hz : r.vector = 0 := Subsingleton.elim _ _
  rw [ChamberRay.dir, hz, map_zero, smul_zero, ← coe_extendParamL, map_zero]

private def botFactors (r : ChamberRay R (⊥ : Submodule ℝ E)) : RayFactors p a r where
  base := B.factors.base
  valid := B.factors.valid
  shifts := B.factors.shifts
  quotient := by
    intro α hα
    refine ⟨fun _ _ => 1, ⟨RayControl.const p 1⟩, fun _ => norm_one, fun x => ?_⟩
    obtain ⟨_, hp, _, hn⟩ := (B.factors.shifts x).regular α hα
    exact Eventually.of_forall fun t => by simp [bot_step, hp, hn]

/-- The zero-dimensional comparison uses the same input coordinates and
identity matrices. All chamber parameters on this ray are zero. -/
def atBot : ForwardRays p R ⊥ b e T where
  keep := B.keep
  measurable := B.measurable
  family := B.family
  ray := (ChamberRay.nonempty R ⊥).some
  factors := B.botFactors _
  blocks := by
    intro j hj Q hQ
    let A := B.blocks j hj Q hQ
    refine { n := A.n
             matrix := fun _ _ => 1
             block := UnitaryBlock.fixed _ (Submonoid.one_mem _)
             source := A.source
             vector := A.vector
             input := A.input
             K := H
             target := fun _ => A.source
             forward := fun _ _ => LinearMap.id
             injective := fun _ _ => Function.injective_id
             onBlock := ?_
             action := ?_ }
    · intro x _
      exact Eventually.of_forall fun t u => by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    · intro x hx
      exact Eventually.of_forall fun t => by
        simp only [bot_step, ShiftRatios.fixed_at_zero, LinearMap.id_apply, one_smul]
        rw [B.origin x hx Q hQ j hj, AdaptedBasis.pull_apply, LinearIsometryEquiv.apply_symm_apply]

theorem atBot_keep : B.atBot.keep = B.keep := rfl

/-- At the central Levi space the induced value acts as the identity between
any two test block vectors. -/
theorem inner_central (hR : IsRootSet R) (ha : IsLeviSpace R a) (x : X) (hx : x ∈ B.keep)
    (i : b.Index) (hi : i ∈ b.block) (j : b.Index) (hj : j ∈ b.block) :
    ⟪b.pull (e x) i, (T x).blockInduced R (centralSpace R) b.block (b.pull (e x))
      (b.pull (e x) j)⟫_ℂ = ⟪b.pull (e x) i, b.pull (e x) j⟫_ℂ := by
  rw [Operators.inner_blockInduced _ _ _ _ _ hi hj,
    inducedValue_central hR ha (B.family x hx i hi j hj) B.factors.valid,
    Operators.matrix, B.origin x hx _ B.factors.valid j hj]

variable [∀ x, CompleteSpace (J x)]

theorem trace_central (hR : IsRootSet R) (ha : IsLeviSpace R a) (x : X) (hx : x ∈ B.keep)
    (A : J x →L[ℂ] J x) (ht : IsTraceClass A)
    (hp : project b.block (b.pull (e x)) ∘L A = A ∧ A ∘L project b.block (b.pull (e x)) = A) :
    operatorTrace ((T x).blockInduced R (centralSpace R) b.block (b.pull (e x)) ∘L A) =
      operatorTrace A := by
  change _ = operatorTrace (ContinuousLinearMap.id ℂ (J x) ∘L A)
  simp_rw [OutsideRatios.InducingKernel.trace_on_block b.block (b.pull (e x)) A _ ht hp]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [B.inner_central hR ha x hx i hi j hj, ContinuousLinearMap.id_apply]

end ForwardRays
end Langlands.TraceFormula.Ordinary.ChamberSplitting
