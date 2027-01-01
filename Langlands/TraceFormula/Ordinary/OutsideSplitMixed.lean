import Langlands.TraceFormula.Ordinary.OutsideSplitLimits
import Langlands.TraceFormula.Ordinary.OutsideSplitChamberBlock

/-! # Splitting the chamber trace on a finite test block -/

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

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a : Submodule ℝ E} (T : Operators a H) (R : Finset E) (c : Family a)

/-- Chamber sum before taking the limit, with an outside scalar on each chamber. -/
def mixedSum (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  ∑ Q ∈ parabolics R a, (theta a Q Λ)⁻¹ • c Q Λ • T Q Λ

theorem inner_mixedSum (Λ : StrongDual ℝ a) (z y : H) :
    ⟪z, T.mixedSum R c Λ y⟫_ℂ = cM R a (familyMul a c (T.matrix z y)) Λ := by
  rw [mixedSum, _root_.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  simp only [_root_.smul_apply, inner_smul_right, familyMul, matrix, mul_comm (theta a Q Λ)⁻¹]

end ChamberSplitting.Operators


namespace OutsideRatios.InducingKernel
open BlockWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {a : Submodule ℝ E} (T : Operators a H) {R : Finset E}
  (s : Finset ι) (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H)
  (ht : IsTraceClass A) (hp : project s b ∘L A = A ∧ A ∘L project s b = A)
  (hR : IsRootSet R) (ha : IsLeviSpace R a)

include ht hp hR ha in
/-- The Levi expansion of a mixed trace requires smooth families only on the test block. -/
theorem trace_mixedSum_limit {c : Family a} {p : Submodule ℝ E → ℂ}
    (hc : HasLimits R a c p) (h : ∀ i ∈ s, ∀ j ∈ s, IsFamily R a (T.matrix (b i) (b j))) :
    Tendsto (fun x : a => operatorTrace (T.mixedSum R c (innerSL ℝ x) ∘L A))
      (approach R a) (𝓝 (∑ U ∈ leviSpaces R a, p U * operatorTrace (T.blockInduced R U s b ∘L A))) := by
  simp_rw [trace_on_block s b A _ ht hp, Finset.mul_sum]
  rw [Finset.sum_comm (s := leviSpaces R a)]
  refine tendsto_finsetSum _ fun i hi => ?_
  rw [Finset.sum_comm (s := leviSpaces R a)]
  refine tendsto_finsetSum _ fun j hj => ?_
  simp only [Operators.inner_blockInduced _ _ _ _ _ hi hj, Operators.inner_mixedSum,
    mul_left_comm (p _) ⟪b j, A (b i)⟫_ℂ, ← Finset.mul_sum]
  exact tendsto_const_nhds.mul (product_induced hR ha hc (h i hi j hj))

end OutsideRatios.InducingKernel

namespace OutsideRatios.SplitDual.Upper
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne) (x : ℝ)

local notation "R₀" => discreteSections F C hC π hπ x
local notation "s₀" => BlockWeight.AdaptedBasis.block (sectionBasis F C hC π hπ dg f)
local notation "bₓ" => twistedBasis F C hC π hπ dg f x
local notation "Aₓ" => InducingSections.action R₀ dg (Subtype.val f)

local notation "χ₀" => discreteCharacter π hπ

variable (V : Finset (FinitePlace F)) (T : Operators axis (discreteSections F C hC π hπ x).E)

/-- The limit of the mixed chamber sum tested against the norm-one action. -/
def mixedTrace : ℂ := limUnder (approach roots axis) (fun y : axis =>
  operatorTrace (T.mixedSum roots (normalizingFamily χ₀ V x) (innerSL ℝ y) ∘L Aₓ))

theorem mixedTrace_limit (hc : HasLimits roots axis (normalizingFamily χ₀ V x) (outsideAt χ₀ V x))
    (ht : TestFamilies F C hC π hπ dg f x T) :
    Tendsto (fun y : axis => operatorTrace
      (T.mixedSum roots (normalizingFamily χ₀ V x) (innerSL ℝ y) ∘L Aₓ)) (approach roots axis)
      (𝓝 (∑ U ∈ leviSpaces roots axis, outsideAt χ₀ V x U *
        operatorTrace (chamberWeight F C hC π hπ dg f U x T ∘L Aₓ))) :=
  InducingKernel.trace_mixedSum_limit T s₀ bₓ Aₓ
    (discreteSections_traceClass F C hC π hπ x dg f)
    (twistedBasis_project F C hC π hπ dg f x) root_set axis_levi hc ht

set_option backward.isDefEq.respectTransparency false in
theorem ae_mixedTrace_eq (h : ramified χ₀ ⊆ V)
    (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) [ν.IsAddHaarMeasure]
    (S : ∀ u : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ),
      Operators axis (discreteSections F C hC π hπ u.val).E)
    (ht : ∀ᵐ u : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) ∂ν, TestFamilies F C hC π hπ dg f u.val (S u)) :
    ∀ᵐ u : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) ∂ν, mixedTrace F C hC π hπ dg f u.val V (S u) =
      ∑ U ∈ leviSpaces roots axis, outsideAt χ₀ V u.val U * operatorTrace
        (chamberWeight F C hC π hπ dg f U u.val (S u) ∘L
          (discreteSections F C hC π hπ u.val).action dg f.val) := by
  filter_upwards [ae_normalizing_hasLimits χ₀ h (discreteCharacter_unitary π hπ) ν,
    ht] with u hc hu
  exact (mixedTrace_limit F C hC π hπ dg f u.val V (S u) hc hu).limUnder_eq

end OutsideRatios.SplitDual.Upper
end Langlands.TraceFormula.Ordinary
