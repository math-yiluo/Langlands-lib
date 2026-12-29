import Langlands.TraceFormula.Ordinary.OutsideKernelAction
import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # A finite-dimensional bound for the compact picture operator -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Analysis.NormalizedAverage
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
open Local.ConstantTerm

section Compact
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (B : C(X × X, ℂ))

/-- Closed subspaces containing all columns also contain every continuous output. -/
theorem profile_mem (W : Submodule ℂ C(X, ℂ)) (hc : IsClosed (W : Set C(X, ℂ)))
    (h : ∀ y, (⟨fun x => B (x,y), by fun_prop⟩ : C(X, ℂ)) ∈ W) (v : Lp ℂ 2 μ) :
    continuousKernelProfile μ B v ∈ W := by
  let b : X → C(X, ℂ) := fun y => ⟨fun x => B (x,y), by fun_prop⟩
  have hb : Continuous b := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact B.continuous.comp continuous_swap
  have hv : Integrable (v : X → ℂ) μ := (Lp.memLp v).integrable (by norm_num)
  have hi : Integrable (fun y => v y • b y) μ :=
    hv.smul_bdd ‖B‖
      (hb.stronglyMeasurable_of_hasCompactSupport (HasCompactSupport.of_compactSpace b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (ContinuousMap.norm_le _ (norm_nonneg B)).mpr
        fun x => B.norm_coe_le_norm (x,y))
  have he : continuousKernelProfile μ B v = ∫ y, v y • b y ∂μ := by
    ext x
    rw [ContinuousMap.integral_apply hi, continuousKernelProfile_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  rw [he]
  exact integral_mem_of_isClosed W hc hi (fun y => W.smul_mem _ (h y))

end Compact

variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group M] [TopologicalSpace M] [T2Space M]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace M] [BorelSpace M]
  (I : IwasawaChart G M) (f : C_c(G, ℂ))
  (dm : Measure M) (du : Measure I.U) (dk : Measure I.K)
  [IsFiniteMeasureOnCompacts dm] [IsFiniteMeasureOnCompacts du] [IsFiniteMeasure dk]

/-- Finiteness of the profiles of the left translates by the compact subgroup. -/
def LeftFinite : Prop :=
  ∃ W : Submodule ℂ (I.K → ℂ), FiniteDimensional ℂ W ∧
    ∀ g : G, (fun k : I.K => f (k.val⁻¹ * g)) ∈ W

theorem column_mem (w : C(M, ℂ)) (W : Submodule ℂ C(I.K, ℂ))
    (hc : IsClosed (W : Set C(I.K, ℂ)))
    (h : ∀ g : G, (⟨fun k : I.K => f (k.val⁻¹ * g), by fun_prop⟩ : C(I.K, ℂ)) ∈ W)
    (l : I.K) :
    (⟨fun k => kernel I f dm du w (k,l), by fun_prop⟩ : C(I.K, ℂ)) ∈ W := by
  let b : M × I.U → C(I.K, ℂ) := fun p =>
    ⟨fun k => w p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val), by fun_prop⟩
  have hb : Continuous b := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [b, ContinuousMap.coe_mk]
    fun_prop
  have hs : HasCompactSupport b := by
    obtain ⟨s, hs, hz⟩ := support_box I f
    apply HasCompactSupport.intro hs
    rintro ⟨m,u⟩ hp
    ext k
    exact mul_eq_zero_of_right _ (hz m u hp k l)
  have hi := hb.integrable_of_hasCompactSupport hs (μ := dm.prod du)
  have he : (⟨fun k => kernel I f dm du w (k,l), by fun_prop⟩ : C(I.K, ℂ)) =
      ∫ p, b p ∂dm.prod du := by
    ext k
    rw [ContinuousMap.integral_apply hi]
    rfl
  rw [he]
  apply integral_mem_of_isClosed W hc hi
  intro p
  have he : b p = w p.1 • (⟨fun k : I.K =>
      f (k.val⁻¹ * (I.i p.1 * p.2.val * l.val)), by fun_prop⟩ : C(I.K, ℂ)) := by
    ext k
    change w p.1 * f (k.val⁻¹ * (I.i p.1 * p.2.val) * l.val) = _ * f _
    rw [mul_assoc k.val⁻¹]
  rw [he]
  exact W.smul_mem _ (h _)

theorem traceClass (hf : LeftFinite I f) (w : C(M, ℂ)) :
    IsTraceClass (operator I f dm du dk w) := by
  obtain ⟨W, hW, h⟩ := hf
  let c := ContinuousMap.coeFnLinearMap (α := I.K) (M := ℂ) ℂ
  let V := W.comap c
  let u : V →ₗ[ℂ] W := (c.domRestrict V).codRestrict W (fun p => p.property)
  have hV : FiniteDimensional ℂ V := by
    apply FiniteDimensional.of_injective u
    exact fun _ _ he => Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val he)))
  let j := ContinuousMap.toLp (E := ℂ) 2 dk ℂ
  let S := V.map j.toLinearMap
  have hS : FiniteDimensional ℂ S := Module.Finite.map V _
  let A := operator I f dm du dk w
  have ha (v : Lp ℂ 2 dk) : A v ∈ S := by
    have hc := V.closed_of_finiteDimensional
    exact ⟨_, profile_mem dk (kernel I f dm du w).toContinuousMap V hc
      (column_mem I f dm du w V hc h) v, rfl⟩
  exact (operatorTrace_finite_compression S.subtypeL (A.codRestrict S ha)).1

theorem trace_of_leftFinite [SFinite dm] [SFinite du] (hf : LeftFinite I f) (δ χ : C(M, ℂ)) :
    operatorTrace (operator I f dm du dk (δ * χ)) =
      ∫ m, descend I f du dk δ m * χ m ∂dm :=
  trace I f dm du dk δ χ (traceClass I f dm du dk hf _)

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
