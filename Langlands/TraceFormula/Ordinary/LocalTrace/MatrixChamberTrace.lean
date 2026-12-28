import Langlands.TraceFormula.Ordinary.LocalTrace.RankOneChamberTrace
import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeightProof
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Finite-dimensional operator weights and their two-factor traces -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily Filter Matrix
open scoped Topology ContDiff Kronecker Matrix.Norms.Elementwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace

open WeightedCharacter WeightedCharacter.BanachWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A finite-level operator family normalized to the identity at zero. -/
structure MatrixChamber (R : Finset E) (a : Submodule ℝ E) (m : Type*)
    [Fintype m] [DecidableEq m] where
  op : Finset E → StrongDual ℝ a → Matrix m m ℂ
  germ : SmoothGerm R a op
  at_zero : ∀ S ∈ parabolics R a, op S 0 = 1

namespace MatrixChamber

variable (c : MatrixChamber R a m) (d : MatrixChamber R a n)

/-- Trace against a fixed test operator. -/
def traceAgainst (A : Matrix m m ℂ) : StrongDual ℂ (Matrix m m ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (X * A).trace
      map_add' := by intros; rw [add_mul, trace_add]
      map_smul' := by intros; rw [smul_mul_assoc, trace_smul]; rfl }

private theorem scalar_germ (L : StrongDual ℂ (Matrix m m ℂ)) :
    IsFamilyGerm R a (fun S Λ => L (c.op S Λ)) := by
  obtain ⟨r, hr, hb⟩ := (Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ a))).eventually_iff.mp
    c.germ
  let b : ContDiffBump (0 : StrongDual ℝ a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hz (Λ : StrongDual ℝ a) (h : Λ ∉ Metric.closedBall 0 r) : b Λ = 0 :=
    b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr h)).le
  refine ⟨fun S Λ => b Λ • L (c.op S Λ), ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    apply contDiff_iff_contDiffAt.mpr
    intro Λ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · exact b.contDiffAt.smul ((L.restrictScalars ℝ).contDiff.contDiffAt.comp Λ ((hb h).1 S hS))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with x hx
    simp only [hz x hx, zero_smul]
  · intro S hS T hT v hv Λ hΛ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · simp only [(hb h).2 S hS T hT v hv hΛ]
    · simp only [hz Λ h, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with Λ hΛ
    intro S _
    simp [show b Λ = 1 from hΛ]

/-- The chamber traces of the family composed with a test operator. -/
def tested (A : Matrix m m ℂ) : ChamberTrace R a where
  plain := A.trace
  chamber S Λ := (c.op S Λ * A).trace
  germ := c.scalar_germ (traceAgainst A)
  at_zero S hS := by rw [c.at_zero S hS, one_mul]

/-- The norm limit through the regular set, used under the root and Levi hypotheses. -/
def operatorWeight : Matrix m m ℂ :=
  limUnder (𝓝[regular R a] 0) (weightedSum R a c.op)

variable (hR : IsRootSet R) (ha : IsLeviSpace R a)

include hR ha in
theorem tendsto_operatorWeight :
    Tendsto (weightedSum R a c.op) (𝓝[regular R a] 0) (𝓝 c.operatorWeight) := by
  obtain ⟨f, _, _, ht, _⟩ := banachWeight R a hR ha c.op c.germ
  exact tendsto_nhds_limUnder ⟨f 0, ht⟩

include hR ha in
theorem hasWeight_tested (A : Matrix m m ℂ) :
    HasWeight R a (c.tested A).chamber (c.operatorWeight * A).trace := by
  have ht := c.tendsto_operatorWeight hR ha
  let L := traceAgainst A
  exact (L.continuous.continuousAt.tendsto.comp ht).congr'
    (Eventually.of_forall (map_weightedSum R a c.op L))

include hR ha in
theorem weighted_tested (A : Matrix m m ℂ) :
    (c.tested A).weighted = (c.operatorWeight * A).trace :=
  (LeviWeights.hasWeight_iff hR ha (c.tested A).germ _).mp (c.hasWeight_tested hR ha A)

private def kron : Matrix m m ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] Matrix (m × n) (m × n) ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (kroneckerBilinear (R := ℝ) (α := ℂ)))

/-- Two operator families evaluated at the same displacement. -/
def tensor : MatrixChamber R a (m × n) where
  op S Λ := (c.op S Λ) ⊗ₖ (d.op S Λ)
  germ := by
    filter_upwards [c.germ, d.germ] with Λ hc hd
    constructor
    · intro S hS
      exact (kron (m := m) (n := n)).isBoundedBilinearMap.contDiff.comp₂_contDiffAt
        (hc.1 S hS) (hd.1 S hS)
    · intro S hS T hT v hv hΛ
      rw [hc.2 S hS T hT v hv hΛ, hd.2 S hS T hT v hv hΛ]
  at_zero S hS := by rw [c.at_zero S hS, d.at_zero S hS, one_kronecker_one]

private theorem trace_ext {x y : ChamberTrace R a} (hp : x.plain = y.plain)
    (hc : x.chamber = y.chamber) : x = y := by
  cases x
  cases y
  simp_all

theorem tested_tensor (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (c.tensor d).tested (A ⊗ₖ B) = (c.tested A).pair (d.tested B) := by
  have h : ((c.tensor d).tested (A ⊗ₖ B)).chamber =
      ((c.tested A).pair (d.tested B)).chamber := by
    funext S Λ
    simp only [tested, tensor, ChamberTrace.pair, familyMul, ← mul_kronecker_mul, trace_kronecker]
  exact trace_ext (trace_kronecker A B) h

include hR ha in
/-- Taking the trace after the operator limit computes the scalar chamber limit. -/
theorem hasWeight_tensor (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    HasWeight R a (familyMul a (c.tested A).chamber (d.tested B).chamber)
      ((c.tensor d).operatorWeight * (A ⊗ₖ B)).trace := by
  have h := (c.tensor d).hasWeight_tested hR ha (A ⊗ₖ B)
  rw [tested_tensor] at h
  exact h

variable (hr : Module.finrank ℝ (relativeSpace R a) = 1)

include hR ha hr in
theorem trace_tensor (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ((c.tensor d).operatorWeight * (A ⊗ₖ B)).trace =
      (c.operatorWeight * A).trace * B.trace + A.trace * (d.operatorWeight * B).trace := by
  rw [← weighted_tested _ hR ha, tested_tensor, ChamberTrace.weighted_pair _ _ hR ha hr,
    weighted_tested _ hR ha, weighted_tested _ hR ha]
  rfl

private theorem trace_unit (u v : m) :
    (single v u (1 : ℂ)).trace = (1 : Matrix m m ℂ) u v := by
  simpa using trace_mul_single (1 : Matrix m m ℂ) v u 1

include hR ha hr in
/-- In relative rank one the weight of the tensor product is a sum of two operators. -/
theorem operatorWeight_tensor :
    (c.tensor d).operatorWeight =
      c.operatorWeight ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ d.operatorWeight := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have ht := c.trace_tensor d hR ha hr (single j i 1) (single l k 1)
  simp only [single_kronecker_single, mul_one, trace_mul_single, MulOpposite.op_one,
    one_smul, trace_unit] at ht
  exact ht

end MatrixChamber

end Langlands.TraceFormula.Ordinary.LocalTrace
