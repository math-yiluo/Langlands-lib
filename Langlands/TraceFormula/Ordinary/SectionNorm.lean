import Langlands.TraceFormula.Ordinary.InducingSections
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The Hilbert norm of sections from restriction to a measure -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open MeasureTheory TopologicalSpace
open scoped Classical InnerProductSpace ENNReal

namespace Langlands.TraceFormula.Ordinary

universe v w

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]

/-- The closed span of the orbit of the chosen unit vector is the irreducible space. -/
theorem UnitaryModel.separable [SeparableSpace M] (π : UnitaryModel.{0,w} M) :
    SeparableSpace π.P.space := by
  let a : M → π.E := fun m => π.ρ m π.P.point.val
  let V := Submodule.span ℂ (Set.range a)
  have hv : V ≤ π.P.space := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact (π.act m π.P.point).property
  have hw := V.topologicalClosure_minimal hv π.P.irreducible.1
  have hne : V.topologicalClosure ≠ ⊥ := by
    have hp : π.P.point.val ∈ V.topologicalClosure := by
      apply V.le_topologicalClosure
      exact Submodule.subset_span ⟨1, by simp [a]⟩
    intro he
    rw [he, Submodule.mem_bot] at hp
    have : π.P.point = 0 := Subtype.ext hp
    simpa [this] using π.P.norm_point
  have hi (m : M) : Set.MapsTo (π.ρ m) (V : Set π.E) V := by
    suffices V ≤ V.comap (π.ρ m) from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨m * n, by simp [a, Module.End.mul_apply]⟩
  have he := (π.P.irreducible.2.2.2 _ hw V.isClosed_topologicalClosure fun m =>
    (hi m).closure (show Continuous (π.ρ m) from
      (show π.E →ₗᵢ[ℂ] π.E from { π.ρ m with norm_map' := π.isometry m }).continuous)).resolve_left hne
  have hs : IsSeparable (V : Set π.E) := (isSeparable_range (π.continuous π.P.point.val)).span
  rw [← he]
  exact hs.closure.separableSpace

namespace InducingSections

variable [MeasurableSpace H] {i : M →* H} {π : UnitaryClass.{0,w} M}
  (R : InducingSections.{v,w} i π) (μ : Measure H)

/-- The given section norm is obtained by integrating on a common measure,
typically supported on the compact subgroup. -/
structure SectionNorm : Prop where
  mem : ∀ x : R.sections, MemLp (R.eval x) 2 μ
  norm : ∀ x : R.sections, ‖(mem x).toLp (R.eval x)‖ = ‖x.val‖

namespace SectionNorm

variable {R μ} (h : R.SectionNorm μ)

def embed : R.sections →ₗᵢ[ℂ] Lp π.model.P.space 2 μ where
  toFun x := (h.mem x).toLp (R.eval x)
  map_add' x y := by
    simp only [map_add]
    exact MemLp.toLp_add (h.mem x) (h.mem y)
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (h.mem x)
  norm_map' x := h.norm x

include h

theorem inner_eq (x y : R.sections) :
    ⟪x.val, y.val⟫_ℂ = ∫ k, ⟪R.eval x k, R.eval y k⟫_ℂ ∂μ := by
  change ⟪x, y⟫_ℂ = _
  rw [← h.embed.inner_map_map x y, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(h.mem x).coeFn_toLp, (h.mem y).coeFn_toLp] with k hx hy
  exact congrArg₂ (inner ℂ) hx hy

theorem integrable_inner (x y : R.sections) :
    Integrable (fun k => ⟪R.eval x k, R.eval y k⟫_ℂ) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (h.embed x) (h.embed y)).congr
  filter_upwards [(h.mem x).coeFn_toLp, (h.mem y).coeFn_toLp] with k hx hy
  exact congrArg₂ (inner ℂ) hx hy

theorem norm_eq {Q : InducingSections.{v,w} i π} (hQ : Q.SectionNorm μ)
    (x : R.sections) (y : Q.sections) (he : R.eval x =ᵐ[μ] Q.eval y) :
    ‖x.val‖ = ‖y.val‖ := by
  rw [← h.norm x, ← hQ.norm y]
  exact congrArg (fun z => ‖z‖) (Lp.ext ((h.mem x).coeFn_toLp.trans (he.trans (hQ.mem y).coeFn_toLp.symm)))

theorem determined {K : Set H} (hk : ∀ᵐ k ∂μ, k ∈ K) (x : R.sections)
    (hx : ∀ k ∈ K, R.eval x k = 0) : x = 0 := by
  apply h.embed.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hk, (h.mem x).coeFn_toLp, Lp.coeFn_zero π.model.P.space 2 μ] with k h₁ h₂ h₃
  exact h₂.trans ((hx k h₁).trans h₃.symm)

theorem separable [SeparableSpace M] [MeasurableSpace.CountablyGenerated H] [SFinite μ] :
    SeparableSpace R.E := by
  have := π.model.separable
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology R.sections :=
    h.embed.isometry.isEmbedding.isInducing.secondCountableTopology
  exact R.dense.denseRange_val.separableSpace continuous_subtype_val

end SectionNorm

end InducingSections
end Langlands.TraceFormula.Ordinary
