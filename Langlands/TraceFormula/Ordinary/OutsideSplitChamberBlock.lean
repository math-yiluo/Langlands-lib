import Langlands.TraceFormula.Ordinary.OutsideSplitWeighted
import Langlands.TraceFormula.Ordinary.ChamberOperators

/-! # Chamber limits on the finite block of a split induced test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Filter Langlands.GMFamily InnerProductSpace
open scoped InnerProductSpace Topology
open Langlands.Global Langlands.CompactIwasawa Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary
open ChamberSplitting OutsideSplitting

namespace ChamberSplitting.Operators

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a : Submodule ℝ E} (T : Operators a H) (R : Finset E) (U : Submodule ℝ E)
  (s : Finset ι) (b : HilbertBasis ι ℂ H)

/-- Take the induced values only between basis vectors in the test block. -/
def blockInduced : H →L[ℂ] H :=
  ∑ i ∈ s, ∑ j ∈ s, inducedValue R a (T.matrix (b i) (b j)) U • rankOne ℂ (b i) (b j)

theorem inner_blockInduced {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ⟪b i, T.blockInduced R U s b (b j)⟫_ℂ = inducedValue R a (T.matrix (b i) (b j)) U := by
  classical
  simp only [blockInduced, _root_.sum_apply, _root_.smul_apply, rankOne_apply, inner_sum,
    inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp [hi, hj]

end ChamberSplitting.Operators

namespace OutsideRatios.InducingKernel
open BlockWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {a : Submodule ℝ E} (T : Operators a H) {R : Finset E} {U : Submodule ℝ E}
  (s : Finset ι) (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
  (ht : IsTraceClass A) (hp : project s b ∘L A = A ∧ A ∘L project s b = A)
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)

include ht hp hR ha hU

theorem trace_blockInduced_limit
    (h : ∀ i ∈ s, ∀ j ∈ s, IsFamily R a (T.matrix (b i) (b j))) :
    Tendsto (fun y : U => operatorTrace (T.sum R U (innerSL ℝ y) ∘L A))
      (approach R U) (𝓝 (operatorTrace (T.blockInduced R U s b ∘L A))) := by
  simp_rw [trace_on_block s b A _ ht hp]
  refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
  simp only [T.inner_blockInduced R U s b hi hj, Operators.inner_sum_eq]
  exact tendsto_const_nhds.mul (induced_limit hR ha (h i hi j hj) hU)

theorem trace_blockInduced_eq (h : ∀ v w, IsFamily R a (T.matrix v w)) :
    operatorTrace (T.blockInduced R U s b ∘L A) = operatorTrace (T.induced R U ∘L A) := by
  simp_rw [trace_on_block s b A _ ht hp]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [T.inner_blockInduced R U s b hi hj, T.inner_induced hR ha h hU]

end OutsideRatios.InducingKernel

namespace OutsideRatios.SplitDual.Upper
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne) (U : Submodule ℝ ℝ) (x : ℝ)

local notation "R₀" => discreteSections F C hC π hπ x
local notation "s₀" => BlockWeight.AdaptedBasis.block (sectionBasis F C hC π hπ dg f)
local notation "bₓ" => twistedBasis F C hC π hπ dg f x
local notation "Aₓ" => InducingSections.action R₀ dg (Subtype.val f)

variable (T : Operators axis (discreteSections F C hC π hπ x).E)

/-- Only the matrix coefficients detected by the induced test must be smooth families. -/
def TestFamilies : Prop := ∀ i ∈ s₀, ∀ j ∈ s₀,
  IsFamily roots axis (T.matrix (bₓ i) (bₓ j))

/-- A finite rank weight even when no bounded limit on the full picture is given. -/
def chamberWeight : (R₀).E →L[ℂ] (R₀).E := T.blockInduced roots U s₀ bₓ

local notation "W₀" => chamberWeight F C hC π hπ dg f U x T

theorem chamberWeight_trace_limit (hU : U ∈ leviSpaces roots axis)
    (ht : TestFamilies F C hC π hπ dg f x T) :
    Tendsto (fun y : U => operatorTrace (T.sum roots U (innerSL ℝ y) ∘L Aₓ))
      (approach roots U) (𝓝 (operatorTrace (W₀ ∘L Aₓ))) :=
  InducingKernel.trace_blockInduced_limit T s₀ bₓ Aₓ
    (discreteSections_traceClass F C hC π hπ x dg f)
    (twistedBasis_project F C hC π hπ dg f x) root_set axis_levi hU ht

theorem chamberWeight_trace_eq (hU : U ∈ leviSpaces roots axis)
    (ht : ∀ v w, IsFamily roots axis (T.matrix v w)) :
    operatorTrace (W₀ ∘L Aₓ) = operatorTrace (T.induced roots U ∘L Aₓ) :=
  InducingKernel.trace_blockInduced_eq T s₀ bₓ Aₓ
    (discreteSections_traceClass F C hC π hπ x dg f)
    (twistedBasis_project F C hC π hπ dg f x) root_set axis_levi hU ht

end OutsideRatios.SplitDual.Upper
end Langlands.TraceFormula.Ordinary
