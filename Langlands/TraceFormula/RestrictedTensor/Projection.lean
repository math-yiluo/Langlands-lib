import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Projections onto fixed vectors of isometric actions

For an action `τ` of a group `K` on a complex Hilbert space `E` by isometries, the vectors
fixed by every `τ k` form a closed subspace `fixedSubspace τ`; `fixedProjection τ` is the
orthogonal projection onto it.

* `fixedProjection_act`, `act_fixedProjection`: with `P = fixedProjection τ`,
  `P ∘ τ k = P = τ k ∘ P`.
* `comp_starProjection_of_adjoint`: an operator `B` with an adjoint `C` (`⟪B x, y⟫ = ⟪x, C y⟫`)
  such that both `B` and `C` map a subspace `M` having an orthogonal projection into itself
  commutes with the orthogonal projection onto `M`.
* `integratedIsometricAction_indicator_subgroup`: let `τ` be an isometric action of a group
  `G` with measurable multiplication and a left-invariant measure `η`, with almost everywhere
  strongly measurable orbit maps, and let `K` be a measurable subgroup whose indicator is
  `η`-integrable. Integrating `τ` against the indicator of `K` gives
  `η(K) • fixedProjection (τ|K)`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.TraceFormula.RestrictedTensor

universe uK uG uE

section Fixed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Type uK} [Group K] (τ : K →* (E →L[ℂ] E))

/-- The vectors fixed by every operator of the action. -/
def fixedSubspace : Submodule ℂ E where
  carrier := {x | ∀ k, τ k x = x}
  add_mem' hx hy k := by rw [map_add, hx k, hy k]
  zero_mem' k := map_zero _
  smul_mem' c x hx k := by rw [map_smul, hx k]

omit [CompleteSpace E] in
theorem mem_fixedSubspace {x : E} : x ∈ fixedSubspace τ ↔ ∀ k, τ k x = x := Iff.rfl

omit [CompleteSpace E] in
theorem isClosed_fixedSubspace : IsClosed (fixedSubspace τ : Set E) := by
  have h : (fixedSubspace τ : Set E) = ⋂ k, {x | τ k x = x} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun k => isClosed_eq (τ k).continuous continuous_id

instance completeSpace_fixedSubspace : CompleteSpace (fixedSubspace τ) :=
  (isClosed_fixedSubspace τ).completeSpace_coe

/-- The orthogonal projection onto the fixed vectors. -/
def fixedProjection : E →L[ℂ] E := (fixedSubspace τ).starProjection

theorem fixedProjection_mem (x : E) : fixedProjection τ x ∈ fixedSubspace τ :=
  (fixedSubspace τ).starProjection_apply_mem x

theorem fixedProjection_eq_self {x : E} (hx : x ∈ fixedSubspace τ) : fixedProjection τ x = x :=
  (Submodule.starProjection_eq_self_iff).mpr hx

theorem fixedProjection_eq_self_iff {x : E} : fixedProjection τ x = x ↔ x ∈ fixedSubspace τ :=
  Submodule.starProjection_eq_self_iff

theorem act_fixedProjection (k : K) : τ k ∘L fixedProjection τ = fixedProjection τ := by
  ext x
  exact fixedProjection_mem τ x k

theorem fixedProjection_idem : fixedProjection τ ∘L fixedProjection τ = fixedProjection τ := by
  ext x
  exact fixedProjection_eq_self τ (fixedProjection_mem τ x)

variable {τ} (hτ : ∀ k x, ‖τ k x‖ = ‖x‖)

include hτ in
omit [CompleteSpace E] in
/-- An isometric action is adjoint to the action of the inverse. -/
theorem inner_act_left (k : K) (x y : E) :
    inner ℂ (τ k x) y = inner ℂ x (τ k⁻¹ y) := by
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (τ k : E →ₗ[ℂ] E)).mp (hτ k) x
    (τ k⁻¹ y)
  have hy : τ k (τ k⁻¹ y) = y := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      mul_inv_cancel, map_one]
    rfl
  simp only [ContinuousLinearMap.coe_coe] at h
  rwa [hy] at h

omit [CompleteSpace E] in
/-- An operator with an adjoint, both mapping a subspace with an orthogonal projection into
itself, commutes with that projection. -/
theorem comp_starProjection_of_adjoint (M : Submodule ℂ E) [M.HasOrthogonalProjection]
    (B C : E →L[ℂ] E) (hBC : ∀ x y, inner ℂ (B x) y = inner ℂ x (C y))
    (hB : ∀ x ∈ M, B x ∈ M) (hC : ∀ x ∈ M, C x ∈ M) :
    B ∘L M.starProjection = M.starProjection ∘L B := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hB _ (M.starProjection_apply_mem x)) fun w hw => ?_).symm
  rw [← map_sub, hBC]
  exact Submodule.starProjection_inner_eq_zero x (C w) (hC w hw)

include hτ in
theorem fixedProjection_act (k : K) : fixedProjection τ ∘L τ k = fixedProjection τ := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fixedProjection_mem τ x)
    fun w hw => ?_
  rw [inner_sub_left, inner_act_left hτ, (mem_fixedSubspace τ).mp hw, ← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero x w hw

/-- An operator commuting with the action and with an adjoint
commuting with the action commutes with the projection onto the fixed vectors. -/
theorem comp_fixedProjection_of_commute (B C : E →L[ℂ] E)
    (hBC : ∀ x y, inner ℂ (B x) y = inner ℂ x (C y))
    (hB : ∀ k, B ∘L τ k = τ k ∘L B) (hC : ∀ k, C ∘L τ k = τ k ∘L C) :
    B ∘L fixedProjection τ = fixedProjection τ ∘L B :=
  comp_starProjection_of_adjoint _ B C hBC
    (fun x hx k => by
      rw [← ContinuousLinearMap.comp_apply, ← hB, ContinuousLinearMap.comp_apply, hx k])
    (fun x hx k => by
      rw [← ContinuousLinearMap.comp_apply, ← hC, ContinuousLinearMap.comp_apply, hx k])

/-- A norm-preserving operator `B` with a right inverse `Binv`, both mapping fixed vectors to
fixed vectors, commutes with the projection onto the fixed vectors. -/
theorem comp_fixedProjection_of_isometry (B Binv : E →L[ℂ] E) (hBn : ∀ x, ‖B x‖ = ‖x‖)
    (hBinv : ∀ x, B (Binv x) = x) (hB : ∀ x ∈ fixedSubspace τ, B x ∈ fixedSubspace τ)
    (hBinvfix : ∀ x ∈ fixedSubspace τ, Binv x ∈ fixedSubspace τ) :
    B ∘L fixedProjection τ = fixedProjection τ ∘L B := by
  refine comp_starProjection_of_adjoint _ B Binv (fun x y => ?_) hB hBinvfix
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (B : E →ₗ[ℂ] E)).mp hBn x (Binv y)
  simp only [ContinuousLinearMap.coe_coe, hBinv] at h
  exact h

end Fixed

section Integration

variable {G : Type uG} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (η : Measure G) [η.IsMulLeftInvariant] (τ : G →* (E →L[ℂ] E))
  (hn : ∀ g x, ‖τ g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => τ g x) η)

/-- **Averaging over a subgroup.** For a left-invariant measure `η` and an isometric action
with almost everywhere strongly measurable orbit maps, the integral of the action against the
`η`-integrable indicator of a measurable subgroup `K` is `η(K)` times the projection onto the
`K`-fixed vectors. -/
theorem integratedIsometricAction_indicator_subgroup (K : Subgroup G)
    (hK : MeasurableSet (K : Set G))
    (hint : Integrable ((K : Set G).indicator fun _ => (1 : ℂ)) η) :
    Analysis.integratedIsometricAction η τ hn hm ((K : Set G).indicator fun _ => (1 : ℂ)) hint =
      η.real (K : Set G) • fixedProjection (τ.comp K.subtype) := by
  have hnK : ∀ (k : K) (x : E), ‖(τ.comp K.subtype) k x‖ = ‖x‖ := fun k x => hn _ x
  set R := Analysis.integratedIsometricAction η τ hn hm ((K : Set G).indicator fun _ => (1 : ℂ))
    hint
  have hRint (x : E) : Integrable (fun g => (K : Set G).indicator (fun _ => (1 : ℂ)) g • τ g x) η :=
    Analysis.isometricActionIntegrand_integrable η τ hn hm _ hint x
  have hRfix (x : E) : R x ∈ fixedSubspace (τ.comp K.subtype) := by
    intro k
    change τ k (R x) = R x
    rw [Analysis.integratedIsometricAction_apply, ← (τ k).integral_comp_comm (hRint x)]
    have h := integral_mul_left_eq_self (μ := η)
      (fun g => (K : Set G).indicator (fun _ => (1 : ℂ)) ((k : G)⁻¹ * g) • τ g x) (k : G)
    simp only [inv_mul_cancel_left] at h
    have hmem : ∀ g : G, (g ∈ (K : Set G)) ↔ ((k : G)⁻¹ * g ∈ (K : Set G)) := fun g => by
      constructor
      · exact fun hg => K.mul_mem (K.inv_mem k.2) hg
      · intro hg
        simpa using K.mul_mem k.2 hg
    calc ∫ g, τ k ((K : Set G).indicator (fun _ => (1 : ℂ)) g • τ g x) ∂η
        = ∫ g, (K : Set G).indicator (fun _ => (1 : ℂ)) g • τ ((k : G) * g) x ∂η :=
          integral_congr_ae (.of_forall fun g => by
            dsimp only
            rw [map_smul, map_mul]
            rfl)
      _ = ∫ g, (K : Set G).indicator (fun _ => (1 : ℂ)) ((k : G)⁻¹ * g) • τ g x ∂η := h
      _ = ∫ g, (K : Set G).indicator (fun _ => (1 : ℂ)) g • τ g x ∂η :=
          integral_congr_ae (.of_forall fun g => by
            dsimp only
            by_cases hg : g ∈ (K : Set G)
            · rw [Set.indicator_of_mem ((hmem g).mp hg), Set.indicator_of_mem hg]
            · rw [Set.indicator_of_notMem (fun h' => hg ((hmem g).mpr h')),
                Set.indicator_of_notMem hg])
  have hRinner (x m : E) (hm' : m ∈ fixedSubspace (τ.comp K.subtype)) :
      inner ℂ m (R x) = (η.real (K : Set G) : ℂ) * inner ℂ m x := by
    rw [Analysis.integratedIsometricAction_apply, ← integral_inner (hRint x)]
    have hpt : ∀ g, inner ℂ m ((K : Set G).indicator (fun _ => (1 : ℂ)) g • τ g x) =
        (K : Set G).indicator (fun _ => inner ℂ m x) g := by
      intro g
      by_cases hg : g ∈ (K : Set G)
      · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_smul]
        have hmg : τ g m = m := hm' ⟨g, hg⟩
        have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (τ g : E →ₗ[ℂ] E)).mp
          (hn g) m x
        simp only [ContinuousLinearMap.coe_coe, hmg] at h
        exact h
      · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_smul, inner_zero_right]
    simp_rw [hpt]
    rw [integral_indicator_const _ hK, Complex.real_smul]
  ext x
  rw [smul_apply]
  have hd : R x - η.real (K : Set G) • fixedProjection (τ.comp K.subtype) x ∈
      fixedSubspace (τ.comp K.subtype) :=
    Submodule.sub_mem _ (hRfix x) (Submodule.smul_mem _ _ (fixedProjection_mem _ x))
  have horth : inner ℂ (R x - η.real (K : Set G) • fixedProjection (τ.comp K.subtype) x)
      (R x - η.real (K : Set G) • fixedProjection (τ.comp K.subtype) x) = 0 := by
    rw [inner_sub_right, hRinner x _ hd, inner_smul_right_eq_smul, Complex.real_smul,
      ← mul_sub, ← inner_sub_right]
    have h0 := Submodule.starProjection_inner_eq_zero (K := fixedSubspace (τ.comp K.subtype))
      x _ hd
    rw [inner_eq_zero_symm] at h0
    exact mul_eq_zero_of_right _ h0
  exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

end Integration

end Langlands.TraceFormula.RestrictedTensor
