import Langlands.TraceFormula.Ordinary.OutsideSplitEntryTest
import Langlands.TraceFormula.Ordinary.OutsideSplitPicture

/-! # Finite support in the inducing classes of the rational split torus -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open scoped CompactlySupported CategoryTheory.MonObj
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
namespace InducingKernel
open Local.ConstantTerm
open private finite_continuous_profiles from Langlands.TraceFormula.Ordinary.OutsideKernelEntries

variable {P X : Type*}

/-- In a finite-dimensional space of profiles, finite support in the first
parameter at each point implies the same support property uniformly in the point. -/
theorem finite_profile_support {K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]
    (a : P → X → K → ℂ) (ha : ∀ p x, a p x ∈ W)
    (h : ∀ k, {p | ∃ x, a p x k ≠ 0}.Finite) : {p | ∃ x k, a p x k ≠ 0}.Finite := by
  let e : K → Module.Dual ℂ W := fun k => (LinearMap.proj k).comp W.subtype
  let b : P → X → W := fun p x => ⟨a p x, ha p x⟩
  let S : Module.Dual ℂ W → Set P := fun l => {p | ∃ x, l (b p x) ≠ 0}
  obtain ⟨s, hs, _, he, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range e)
  have hf : ∀ l ∈ (s : Set (Module.Dual ℂ W)), (S l).Finite := by
    intro l hl
    obtain ⟨k, rfl⟩ := hs hl
    exact h k
  apply (s.finite_toSet.biUnion hf).subset
  rintro p ⟨x,k,hk⟩
  by_contra hp
  let u : Module.Dual ℂ W →ₗ[ℂ] ℂ :=
    { toFun := fun l => l (b p x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hz : Submodule.span ℂ (Set.range e) ≤ LinearMap.ker u := by
    rw [← he]
    refine Submodule.span_le.mpr fun l hl => ?_
    exact show l (b p x) = 0 from by
      by_contra hn
      exact hp (Set.mem_biUnion hl (show p ∈ S l from ⟨x, hn⟩))
  exact hk (hz (Submodule.subset_span (Set.mem_range_self k)))

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group M] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ)) (dm : Measure M) (du : Measure I.U)
  (dk : Measure I.K) [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du]
  [IsFiniteMeasure dk]

/-- Finitely many inducing labels suffice for all twists of the whole operator. -/
theorem finite_operator_support (w : P → X → C(M, ℂ)) (hl : LeftFinite I f) (hr : RightFinite I f)
    (h : ∀ k l : I.K, {p | ∃ x, kernel I f dm du (w p x) (k,l) ≠ 0}.Finite) :
    {p | ∃ x, operator I f dm du dk (w p x) ≠ 0}.Finite := by
  obtain ⟨W, hW, a⟩ := hl
  obtain ⟨Z, hZ, b⟩ := hr
  let c := ContinuousMap.coeFnLinearMap (α := I.K) (M := ℂ) ℂ
  have := finite_continuous_profiles W
  have := finite_continuous_profiles Z
  let B := fun p x (k l : I.K) => kernel I f dm du (w p x) (k,l)
  have hrow : ∀ k, {p | ∃ x l, B p x k l ≠ 0}.Finite := fun k =>
    finite_profile_support Z (fun p x l => B p x k l)
      (fun p x => row_mem I f dm du (w p x) _ (Z.comap c).closed_of_finiteDimensional b k) (h k)
  have hcol := finite_profile_support W (fun p (z : X × I.K) k => B p z.1 k z.2)
    (fun p z => column_mem I f dm du (w p z.1) _ (W.comap c).closed_of_finiteDimensional a z.2)
    (fun k => (hrow k).subset (by rintro p ⟨⟨x,l⟩,hx⟩; exact ⟨x,l,hx⟩))
  apply hcol.subset
  rintro p ⟨x,hx⟩
  by_contra hp
  have hz : ∀ k l : I.K, kernel I f dm du (w p x) (k,l) = 0 := fun k l =>
    Classical.byContradiction fun hn => hp ⟨(x,l),k,hn⟩
  apply hx
  ext v
  refine (operator_apply I f dm du dk (w p x) v).trans ?_
  simp only [hz, zero_mul, integral_zero]
  exact (Lp.coeFn_zero ℂ 2 dk).symm

end InducingKernel

namespace SplitDual.Upper
open InducingKernel
universe w
variable (A : TestCompacts ℚ (ambientGroup ℚ)) (hA : IsMaximalCompact A.K)
  (D : DiscreteComponent.{w} ℚ (group ℚ))

local notation "P₀" => (Σ t : ℝ, D.support t)
local notation "I₀" => testChart ℚ A hA
local notation "du" => unipotentMeasure ℚ A hA
local notation "dk" => compactMeasure ℚ A hA
local notation "M₀" => AdelicGroupPoints ℚ (group ℚ)

theorem finite_normalizedOp (f : A.ordinary.space) :
    {p : P₀ | ∃ x, normalizedOp ℚ A hA f (orbitCharacter D p.2) x ≠ 0}.Finite := by
  let w : P₀ → ℝ → C(M₀, ℂ) := fun p x =>
    ⟨onAdeles (twist (orbitCharacter D p.2) x), continuous_onAdeles _⟩
  refine finite_operator_support I₀ (adelicTest A f) Measure.haar du dk (fun p x => density ℚ * w p x)
    (leftFinite_ordinary I₀ A f (testChart_infinite ℚ A hA))
    (rightFinite_ordinary I₀ A f (testChart_infinite ℚ A hA)) ?_
  intro k l
  let a := entryTest I₀ (adelicTest A f) du (density ℚ) k l
  let g : D.A.D.ordinary.space := ⟨a, rational_ordinary _ a (smooth_torusEntry ℚ A hA f k l)⟩
  apply (finite_rationalVisible D g).subset
  rintro p ⟨x,hx⟩
  refine ⟨x, ?_⟩
  rw [kernel_eq_integral_entryTest] at hx
  exact hx

variable (dg : Measure (normOneSubgroup ℚ (ambientGroup ℚ))) [dg.IsHaarMeasure]

/-- All discrete pairs with nonzero action on sections for some real twist. -/
def sectionVisible (f : A.normOne) : Set P₀ :=
  {p | ∃ x : ℝ, (discreteSections ℚ A hA p.2.val (occurs_main D p.2.property) x).action dg f.val ≠ 0}

private theorem smul_operator_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (c : ℂ) (h : T = 0) : c • T = 0 := by rw [h, smul_zero]

theorem finite_sectionVisible (f : A.normOne) : (sectionVisible A hA D dg f).Finite := by
  obtain ⟨a, rfl⟩ := A.toNormOne_surjective f
  apply (finite_normalizedOp A hA D a).subset
  rintro p ⟨x,hx⟩
  refine ⟨x, fun hn => hx ?_⟩
  rw [show (A.toNormOne a).val = A.restrict a from rfl, discreteSections_action]
  unfold orbitCharacter at hn
  have hz : principalOp ℚ A hA (discreteCharacter p.2.val (occurs_main D p.2.property)) x
      (discreteCharacter_unitary p.2.val (occurs_main D p.2.property)) a = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    rw [principalOp_val, hn]
    rfl
  exact smul_operator_zero _ (ambientScale ℚ A hA dg : ℂ) hz

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
