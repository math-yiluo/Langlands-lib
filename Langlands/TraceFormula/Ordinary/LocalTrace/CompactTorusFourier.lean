import Langlands.Stabilization.Local.CompactExtensionProof
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The diagonal spectral integral on a compact abelian quotient -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis.CompactCharacterCompleteness
open scoped ComplexConjugate InnerProductSpace Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus

variable {Q : Type u} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
  (μ : Measure Q) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.WeaklyRegular]

/-- The value of the character distribution at a continuous test. -/
def trace (f : C(Q, ℂ)) (χ : PontryaginDual Q) : ℂ :=
  ∫ x, f x * (χ x : ℂ) ∂μ

/-- The diagonal pair of characters, with conjugation on the second factor. -/
def diagonal (f g : C(Q, ℂ)) (χ : PontryaginDual Q) : ℂ :=
  trace μ f χ * conj (trace μ g χ)

/-- The vector representing integration against `χ`. -/
def vector (χ : PontryaginDual Q) : Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ (complexMap χ⁻¹)

omit [T2Space Q] [IsTopologicalGroup Q] [μ.IsMulLeftInvariant] [μ.WeaklyRegular] in
theorem inner_vector (χ : PontryaginDual Q) (f : C(Q, ℂ)) :
    ⟪vector μ χ, ContinuousMap.toLp 2 μ ℂ f⟫_ℂ = trace μ f χ := by
  rw [vector, ContinuousMap.inner_toLp, trace]
  simp

omit [T2Space Q] [μ.WeaklyRegular] in
theorem orthonormal : Orthonormal ℂ (vector μ) := by
  rw [orthonormal_iff_ite]
  intro χ η
  change ⟪vector μ χ, ContinuousMap.toLp 2 μ ℂ (complexMap η⁻¹)⟫_ℂ = _
  rw [inner_vector, trace]
  have h : (fun x => complexMap η⁻¹ x * (χ x : ℂ)) =
      fun x => ((η⁻¹ * χ) x : ℂ) := by
    funext x
    rfl
  rw [h]
  split_ifs with he
  · subst χ
    simp
  · exact integral_eq_zero μ _ (mt inv_mul_eq_one.mp (Ne.symm he))

omit [μ.IsMulLeftInvariant] in
theorem dense_span :
    ⊤ ≤ (Submodule.span ℂ (Set.range (vector μ))).topologicalClosure := by
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℂ : C(Q, ℂ) →L[ℂ] Lp ℂ 2 μ) :=
    ContinuousMap.toLp_denseRange _ _ _ (by norm_num)
  have hs := span_topologicalClosure_eq_top (⊤ : Subgroup (PontryaginDual Q)) (by
    intro x y h
    obtain ⟨χ, hχ⟩ := Stabilization.Local.CompactExtension.separates (x / y) (div_ne_one.mpr h)
    refine ⟨⟨χ, Subgroup.mem_top _⟩, fun e => hχ ?_⟩
    rw [map_div]
    exact div_eq_one.mpr e)
  have hmap := hd.topologicalClosure_map_submodule hs
  rw [Submodule.map_span] at hmap
  refine hmap.ge.trans (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨χ, rfl⟩, rfl⟩
  exact ⟨χ.val⁻¹, by rw [vector, inv_inv]; rfl⟩

/-- Parseval with the convention `χ(f) = ∫ f(x) χ(x) dx`. -/
theorem hasSum_diagonal (f g : C(Q, ℂ)) :
    HasSum (diagonal μ f g) (∫ x, f x * conj (g x) ∂μ) := by
  have h := (HilbertBasis.mk (orthonormal μ) (dense_span μ)).hasSum_inner_mul_inner
    (ContinuousMap.toLp 2 μ ℂ g) (ContinuousMap.toLp 2 μ ℂ f)
  rw [ContinuousMap.inner_toLp] at h
  refine h.congr_fun fun χ => ?_
  rw [HilbertBasis.coe_mk, ← inner_conj_symm, inner_vector, inner_vector, mul_comm]
  rfl

variable [MeasurableSpace (PontryaginDual Q)] [MeasurableSingletonClass (PontryaginDual Q)]

theorem integrable_diagonal (f g : C(Q, ℂ)) :
    Integrable (diagonal μ f g) Measure.count :=
  integrable_count_iff.mpr (hasSum_diagonal μ f g).summable.norm

theorem integral_diagonal (f g : C(Q, ℂ)) :
    ∫ χ, diagonal μ f g χ ∂Measure.count = ∫ x, f x * conj (g x) ∂μ := by
  rw [Measure.count, integral_sum_measure (integrable_diagonal μ f g)]
  simpa only [integral_dirac] using (hasSum_diagonal μ f g).tsum_eq

end Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus
