import Langlands.TraceFormula.RestrictedTensor.Unramified
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Smooth rank-one coefficients in a unitary occurrence -/

noncomputable section

open MeasureTheory
open Langlands.HarmonicAnalysis

set_option autoImplicit false

namespace Langlands.TraceFormula.RestrictedTensor

universe uG uE uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- A normalized smooth rank-one operator gives a smooth vector and a smooth functional
fixed by the same compact open group. -/
theorem exists_rankOne_fixed_pair (ψ : Module.Dual ℂ V) (w : V)
    (hψw : ψ w = 1) (h : IsSmoothFiniteRank ρ (ψ.smulRight w)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      w ∈ fixedVectors ρ K.toSubgroup ∧ ∀ k ∈ K, ψ.comp (ρ k) = ψ := by
  obtain ⟨K, hK, hright, hleft⟩ := h
  refine ⟨K, hK, ?_, ?_⟩
  · simpa only [LinearMap.smulRight_apply, hψw, one_smul] using hleft w
  · intro k hk
    ext v
    have hv := congrArg (fun L : Module.End ℂ V => ψ (L v)) (hright k hk)
    simpa only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul,
      hψw, smul_eq_mul, mul_one] using hv

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E))

/-- An injective occurrence of an admissible representation into an isometric Hilbert action
realizes each normalized smooth rank-one coefficient as a coefficient of two compact-open
fixed Hilbert vectors. -/
def RankOneOccurrenceCoefficientRealizationStatement [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] : Prop :=
  IsAdmissible ρ →
  ∀ (j : V →ₗ[ℂ] E), Function.Injective j →
    (∀ g v, j (ρ g v) = π g (j v)) → (∀ g x, ‖π g x‖ = ‖x‖) →
    ∀ (ψ : Module.Dual ℂ V) (w : V), ψ w = 1 → IsSmoothFiniteRank ρ (ψ.smulRight w) →
    ∃ (K : OpenSubgroup G) (y : E), IsCompact (K : Set G) ∧
      (∀ k ∈ K, π k y = y ∧ π k (j w) = j w) ∧
      ∀ g, ψ (ρ g w) = inner ℂ y (π g (j w))

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Represent the functional on the finite-dimensional image of fixed vectors by the
inner product, then extend the identity by the normalized compact average. -/
theorem rankOneOccurrenceCoefficientRealization :
    RankOneOccurrenceCoefficientRealizationStatement π (ρ := ρ) μ := by
  intro hρ j hjinj hj hπn ψ w hψw hRank
  obtain ⟨K, hK, hw, hψ⟩ := exists_rankOne_fixed_pair ψ w hψw hRank
  let VK := fixedVectors ρ K.toSubgroup
  let jK : VK →ₗ[ℂ] E := j.comp VK.subtype
  let W := LinearMap.range jK
  let e : VK ≃ₗ[ℂ] W := LinearEquiv.ofInjective jK (hjinj.comp Subtype.val_injective)
  let : FiniteDimensional ℂ VK := hρ.2 K
  let : FiniteDimensional ℂ W := LinearMap.finiteDimensional_range jK
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let L : W →L[ℂ] ℂ := (ψ.comp (VK.subtype.comp e.symm.toLinearMap)).toContinuousLinearMap
  obtain ⟨y, hy⟩ := (InnerProductSpace.toDual ℂ W).surjective L
  have hyK (k : G) (hk : k ∈ K) : π k (y : E) = (y : E) := by
    obtain ⟨v, hv⟩ := y.property
    change j (v : V) = (y : E) at hv
    have hfix : ρ k (v : V) = (v : V) := v.property ⟨k, hk⟩
    rw [← hv, ← hj, hfix]
  have hL (v : VK) : inner ℂ (y : E) (j (v : V)) = ψ (v : V) := by
    have h := DFunLike.congr_fun hy (e v)
    change inner ℂ (y : E) (j (v : V)) = ψ ((e.symm (e v) : VK) : V) at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  let ℓ : Module.Dual ℂ V := (innerSL ℂ (y : E)).toLinearMap.comp j
  have hℓ (k : G) (hk : k ∈ K) : ℓ.comp (ρ k) = ℓ := by
    ext v
    change inner ℂ (y : E) (j (ρ k v)) = inner ℂ (y : E) (j v)
    rw [hj]
    have h := inner_act_left hπn k⁻¹ (y : E) (j v)
    rw [inv_inv, hyK k⁻¹ (K.inv_mem hk)] at h
    exact h.symm
  let P := Hecke.heckeAction μ ρ hρ.1 (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)
  have hall (v : V) : ψ v = ℓ v := by
    let vK : VK := ⟨P v, Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ.1 K hK v⟩
    calc ψ v = ψ (P v) := (apply_normalizedIndicator_of_rightInvariant μ hρ.1 K hK ψ hψ v).symm
      _ = ℓ (P v) := (hL vK).symm
      _ = ℓ v := apply_normalizedIndicator_of_rightInvariant μ hρ.1 K hK ℓ hℓ v
  refine ⟨K, (y : E), hK, fun k hk => ⟨hyK k hk, ?_⟩, fun g => ?_⟩
  · have hfix : ρ k w = w := hw ⟨k, hk⟩
    rw [← hj, hfix]
  · rw [hall]
    change inner ℂ (y : E) (j (ρ g w)) = _
    rw [hj]

end Langlands.TraceFormula.RestrictedTensor
