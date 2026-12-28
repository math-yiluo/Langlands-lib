import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitTerm

/-! # Constant term of the unfolded geometric expression for SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The density integrated on the elliptic locus times the group. -/
def ellipticDensity (f₁ f₂ : G → ℂ) (z : G × G) : ℂ :=
  f₁ z.1 * conj (f₂ (z.2⁻¹ * z.1 * z.2))

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F))

/-- Restrict the conjugating element to the Cartan cutoff. -/
def ellipticTruncation (f₁ f₂ : G → ℂ) (T : lattice F) : ℂ :=
  ∫ z, ellipticDensity f₁ f₂ z * (truncationData F).truncation T z.2
    ∂(dg.restrict (ellipticSet F)).prod dg

variable [BorelSpace (SpecialLinearGroup (Fin 2) F)] [SigmaFinite dg]

/-- Absolute convergence on the elliptic locus gives the actual limit without a linear term. -/
theorem ellipticTruncation_tendsto (f₁ f₂ : G → ℂ)
    (hi : Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg)) (δ : ℝ) :
    (∀ T : lattice F, Integrable
      (fun z => ellipticDensity f₁ f₂ z * (truncationData F).truncation T z.2)
      ((dg.restrict (ellipticSet F)).prod dg)) ∧
    Tendsto (ellipticTruncation dg f₁ f₂) (regionFilter (lattice F) root δ)
      (𝓝 (ellipticTerm F dg f₁ f₂)) := by
  let μ := (dg.restrict (ellipticSet F)).prod dg
  let g := fun (T : lattice F) (z : G × G) =>
    ellipticDensity f₁ f₂ z * (truncationData F).truncation T z.2
  have hg (T : lattice F) : Integrable (g T) μ := by
    have he : g T = (Prod.snd ⁻¹' (truncationData F).truncationSet T).indicator
        (ellipticDensity f₁ f₂) := by
      funext z
      classical
      simp only [g, TruncationData.truncation_apply, Set.indicator_apply, Set.mem_preimage]
      split_ifs <;> simp_all only [mul_one, mul_zero]
    rw [he]
    exact hi.indicator ((isClopen_truncationSet T).isClosed.measurableSet.preimage measurable_snd)
  have hb (T : lattice F) (z : G × G) : ‖g T z‖ ≤ ‖ellipticDensity f₁ f₂ z‖ := by
    unfold g
    rw [TruncationData.truncation_apply]
    split <;> simp
  have hl (z : G × G) : Tendsto (fun T => g T z) (regionFilter (lattice F) root δ)
      (𝓝 (ellipticDensity f₁ f₂ z)) := by
    have hn : Tendsto (fun T : lattice F => ‖(T : ℝ)‖) (regionFilter (lattice F) root δ) atTop :=
      tendsto_comap.mono_left inf_le_left
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually (eventually_subset_truncationSet (isCompact_singleton
      (x := z.2)))] with T hT
    have hm : z.2 ∈ (truncationData F).truncationSet T := by
      simpa only [mem_truncationSet_iff_radius, Real.norm_eq_abs, abs_abs] using
        hT (Set.mem_singleton z.2)
    simp only [g, TruncationData.truncation_apply, ite_eq_left hm, mul_one]
  have he : ellipticTerm F dg f₁ f₂ = ∫ z, ellipticDensity f₁ f₂ z ∂μ := by
    rw [ellipticTerm, integral_prod _ hi]
    simp only [ellipticDensity, integral_const_mul]
  have : (regionFilter (lattice F) root δ).IsCountablyGenerated := by
    unfold regionFilter
    infer_instance
  rw [he]
  exact ⟨hg, tendsto_integral_filter_of_dominated_convergence (F := g)
    (fun z => ‖ellipticDensity f₁ f₂ z‖) (Eventually.of_forall fun T => (hg T).aestronglyMeasurable)
    (Eventually.of_forall fun T => ae_of_all _ (hb T)) hi.norm (ae_of_all _ hl)⟩

variable [LocallyCompactSpace F] [SecondCountableTopology F]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant] [SigmaFinite dt]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) [SigmaFinite dq]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  {ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
  (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))

local notation "v" => orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume))

/-- The elliptic and split contributions with their cutoffs and relative Weyl factors. -/
def unfoldedGeometric (f₁ f₂ : G → ℂ) (T : lattice F) : ℂ :=
  ellipticTruncation dg f₁ f₂ T + (1 / 2 : ℂ) * splitTruncation dt dq f₁ f₂ T

include ht hℓ hΛ hU in
theorem unfoldedGeometric_hasConstantTerm (f₁ f₂ : G → ℂ)
    (he : Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg))
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * (v z.2 : ℂ)) (dt.prod (dq.prod dq)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (unfoldedGeometric dg dt dq f₁ f₂) (geometricSide F dg dt dq f₁ f₂) := by
  have hc : HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (ellipticTruncation dg f₁ f₂) (ellipticTerm F dg f₁ f₂) := by
    refine ⟨affineWeight _ 0 (ellipticTerm F dg f₁ f₂), ?_, affineWeight_constantTerm ..⟩
    simpa only [affineWeight_eval, zero_mul, zero_add, sub_self] using
      (ellipticTruncation_tendsto dg f₁ f₂ he δ).2.sub_const (ellipticTerm F dg f₁ f₂)
  have hs := (splitTruncation_hasConstantTerm dt dq hℓ hΛ hU ht f₁ f₂ hf hv hδ hδ').2.2
  exact hc.add (hs.smul (1 / 2))

include ht hℓ hΛ hU in
/-- Conditional geometric expansion from the finite-parameter unfolding. -/
theorem geometricSide_of_unfolding (ν : Measure (G ⧸ Subgroup.center G)) (f₁ f₂ : G → ℂ)
    (he : Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg))
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * (v z.2 : ℂ)) (dt.prod (dq.prod dq)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2)
    (hun : ∀ᶠ T : lattice F in regionFilter (lattice F) root δ,
      truncatedKernel ν ν (truncationData F) f₁ f₂ T = unfoldedGeometric dg dt dq f₁ f₂ T) :
    localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ =
      geometricSide F dg dt dq f₁ f₂ := by
  apply localDistribution_eq_of_hasConstantTerm
  · rw [regionFilter_eq_one _ hδ hδ']; exact hU
  obtain ⟨P, hp, hc⟩ := unfoldedGeometric_hasConstantTerm dg dt dq ht hℓ hΛ hU f₁ f₂ he hf hv hδ hδ'
  refine ⟨P, hp.congr' ?_, hc⟩
  filter_upwards [hun] with T hT
  simp only [hT]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
