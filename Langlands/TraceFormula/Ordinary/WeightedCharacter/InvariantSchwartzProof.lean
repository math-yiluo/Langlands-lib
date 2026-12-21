import Langlands.TraceFormula.Ordinary.WeightedCharacter.InvariantSchwartz

/-! # Continuous maps into the invariant Schwartz quotient -/

noncomputable section
open Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.InvariantSchwartz

universe u v w

variable {P : Type u} {C : Type v} [TopologicalSpace C] [AddCommGroup C] [Module ℂ C]
    (Θ : P → C →L[ℂ] ℂ)

@[simp]
theorem projection_representative (x : InvariantSchwartz Θ) :
    projection Θ (representative Θ x) = x :=
  ((traceKernel Θ).mkQ_surjective x).choose_spec

@[simp]
theorem eval_projection (π : P) (g : C) :
    eval Θ π (projection Θ g) = Θ π g := rfl

theorem virtualEval_apply (τ : P →₀ ℂ) (x : InvariantSchwartz Θ) :
    virtualEval Θ τ x = τ.sum fun π a => a * eval Θ π x := by
  simp [virtualEval, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]

theorem virtualEval_projection (f : C) (τ : P →₀ ℂ) :
    virtualEval Θ τ (projection Θ f) = τ.sum fun π a => a * Θ π f := by
  rw [virtualEval_apply]
  rfl

theorem ext_eval {x y : InvariantSchwartz Θ} (h : ∀ π, eval Θ π x = eval Θ π y) : x = y := by
  obtain ⟨f, rfl⟩ := (traceKernel Θ).mkQ_surjective x
  obtain ⟨g, rfl⟩ := (traceKernel Θ).mkQ_surjective y
  refine (Submodule.Quotient.eq _).2 ((Submodule.mem_iInf _).2 fun π => ?_)
  change Θ π (f - g) = 0
  rw [map_sub, sub_eq_zero]
  exact h π

theorem eq_projection_iff (Φ : C →L[ℂ] InvariantSchwartz Θ) :
    (∀ π f, eval Θ π (Φ f) = Θ π f) ↔ Φ = projection Θ := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun f => ext_eval Θ fun π => h π f
  · rintro rfl
    exact eval_projection Θ

variable {D : Type w} [TopologicalSpace D] [AddCommGroup D] [Module ℂ D]
    (W : P → D →L[ℂ] ℂ)

theorem virtualEval_of_match (Φ : D →L[ℂ] InvariantSchwartz Θ)
    (h : ∀ π f, eval Θ π (Φ f) = W π f) (τ : P →₀ ℂ) (f : D) :
    virtualEval Θ τ (Φ f) = τ.sum fun π a => a * W π f := by
  simp only [virtualEval_apply, h]

/-- A nonzero dilation brings any test into the range of the local lifting property. -/
theorem exists_lift [ContinuousSMul ℂ D] (h : HasSmallLifts Θ W) (f : D) :
    ∃ x : InvariantSchwartz Θ, ∀ π, eval Θ π x = W π f := by
  have ht : Tendsto (fun z : ℂ => z • f) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z • f) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  obtain ⟨z, ⟨g, -, hg⟩, hz⟩ :=
    ((ht.eventually (h Set.univ univ_mem)).and eventually_mem_nhdsWithin).exists
  refine ⟨z⁻¹ • projection Θ g, fun π => ?_⟩
  rw [map_smul, eval_projection, hg, map_smul, inv_smul_smul₀ (show z ≠ 0 from hz)]

variable [IsTopologicalAddGroup C]

theorem smallLifts_of_match (Φ : D →L[ℂ] InvariantSchwartz Θ)
    (h : ∀ π f, eval Θ π (Φ f) = W π f) : HasSmallLifts Θ W := by
  intro U hU
  obtain ⟨V, hVU, hV, h0⟩ := mem_nhds_iff.mp hU
  have ho : IsOpen (projection Θ '' V) := (traceKernel Θ).isOpenMap_mkQ V hV
  have hn : projection Θ '' V ∈ 𝓝 (Φ 0) :=
    ho.mem_nhds ⟨0, h0, (map_zero _).trans (map_zero Φ).symm⟩
  filter_upwards [Φ.continuous.continuousAt.preimage_mem_nhds hn] with f hf
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨g, hVU hg, fun π => ?_⟩
  rw [← eval_projection Θ, he, h]

theorem existsUnique_of_smallLifts [IsTopologicalAddGroup D] [ContinuousSMul ℂ D]
    (h : HasSmallLifts Θ W) :
    ∃! Φ : D →L[ℂ] InvariantSchwartz Θ, ∀ π f, eval Θ π (Φ f) = W π f := by
  choose F hF using exists_lift Θ W h
  let L : D →ₗ[ℂ] InvariantSchwartz Θ :=
    { toFun := F
      map_add' := by
        intro f g
        exact ext_eval Θ fun π => by simp only [map_add, hF]
      map_smul' := by
        intro a f
        exact ext_eval Θ fun π => by simp only [map_smul, hF, RingHom.id_apply] }
  have hc : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero]
    intro U hU
    have hv : projection Θ ⁻¹' U ∈ 𝓝 (0 : C) :=
      (projection Θ).continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    change ∀ᶠ f in 𝓝 (0 : D), F f ∈ U
    filter_upwards [h _ hv] with f hf
    obtain ⟨g, hg, he⟩ := hf
    have hfg : F f = projection Θ g :=
      ext_eval Θ fun π => (hF f π).trans (he π).symm
    exact hfg.symm ▸ (show projection Θ g ∈ U from hg)
  refine ⟨⟨L, hc⟩, fun π f => hF f π, ?_⟩
  intro Ψ hΨ
  exact ContinuousLinearMap.ext fun f => ext_eval Θ fun π => (hΨ π f).trans (hF f π).symm

theorem liftCriterion : LiftCriterionStatement.{u,v,w} := by
  intro P C _ _ _ _ Θ
  refine ⟨projection_representative Θ, virtualEval_projection Θ, eq_projection_iff Θ, ?_⟩
  intro D _ _ _ _ _ W
  exact ⟨existsUnique_of_smallLifts Θ W, fun ⟨Φ, h, _⟩ => smallLifts_of_match Θ W Φ h⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.InvariantSchwartz
