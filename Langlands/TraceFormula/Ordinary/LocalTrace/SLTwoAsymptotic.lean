import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoAbsolute
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoKernelBounds
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSlice
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTruncationStatement

/-! # Truncation asymptotics before identifying the constant term -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- Every regular region for the positive root refines the one at parameter one. -/
theorem regionFilter_le_one (Λ : AddSubgroup ℝ) {δ : ℝ} (hδ : 0 < δ) :
    regionFilter Λ root δ ≤ regionFilter Λ root 1 := by
  rcases le_total δ 1 with h | h
  · exact (regionFilter_eq_one Λ hδ (by linarith)).le
  apply inf_le_inf_left
  apply principal_mono.mpr
  exact fun T hT i => (mul_le_mul_of_nonneg_right h (norm_nonneg (T : ℝ))).trans (hT i)

section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) [SigmaFinite dq]

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "v" ℓ => orbitalWeight (volumeWeight F (ENNReal.ofReal (ℓ : ℝ)⁻¹ • volume))

/-- The constant obtained by integrating the split affine comparison with weight `1 - v`
and adding the elliptic limit. -/
def integratedConstant (ℓ : ℝ) (f₁ f₂ : G → ℂ) : ℂ :=
  ellipticTerm F dg f₁ f₂ + (1 / 2 : ℂ) *
    ((∫ z, splitDensity f₁ f₂ z ∂dt.prod (dq.prod dq)) -
      ∫ z, splitDensity f₁ f₂ z * ((v ℓ) z.2 : ℂ) ∂dt.prod (dq.prod dq))

/-- A single asymptotic constant for all positive regularity parameters. -/
theorem asymptotic_of_weyl (hw : IsWeilQuotient F dg dt dq) (hW : IsWeylIntegral dg dt dq)
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    {ζ : Subgroup.center G →* Circle} {f₁ f₂ : G → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (hk : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ζ f₁) (he₂ : IsEquivariant (Subgroup.center G) ζ f₂)
    (he : Integrable (ellipticDensity f₁ f₂) ((dg.restrict (ellipticSet F)).prod dg))
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * ((v ℓ) z.2 : ℂ)) (dt.prod (dq.prod dq)))
    {δ : ℝ} (hδ : 0 < δ) :
    let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => truncatedKernel ν ν (truncationData F) f₁ f₂ T)
      (integratedConstant dg dt dq ℓ f₁ f₂) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  obtain ⟨hi, hs⟩ := orbitalCutoff_hasConstantTerm dt ht hℓ hΛ
    (p := fun z : diagonal F × Q × Q => z.2) continuous_snd hf hv (δ := 1) one_pos (by norm_num)
  have hc : HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (ellipticTruncation dg f₁ f₂) (ellipticTerm F dg f₁ f₂) := by
    refine ⟨affineWeight _ 0 (ellipticTerm F dg f₁ f₂), ?_, affineWeight_constantTerm ..⟩
    simpa only [affineWeight_eval, zero_mul, zero_add, sub_self] using
      (ellipticTruncation_tendsto dg f₁ f₂ he 1).2.sub_const (ellipticTerm F dg f₁ f₂)
  obtain ⟨E, hE, heq⟩ := hc.add (hs.smul (1 / 2))
  intro ν
  have hunfold : (fun T : lattice F => truncatedKernel ν ν (truncationData F) f₁ f₂ T) =
      unfoldedGeometric dg dt dq f₁ f₂ := funext fun T =>
    truncatedKernel_eq_unfolded dg dt dq hw hW h₁ h₂ hk he₁ he₂ T (hi T)
  rw [hunfold]
  exact ⟨E, hE.mono_left (regionFilter_le_one _ hδ), heq⟩

end

/-- Ordinary Weyl integration for the normalized measures in the local `SL₂` formula. -/
def IsOrdinaryWeylFamily : Prop :=
  ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
      [LocallyCompactSpace K] [CharZero K] [MeasurableSpace (SpecialLinearGroup (Fin 2) K)]
      [BorelSpace (SpecialLinearGroup (Fin 2) K)]
      (μ : Measure (SpecialLinearGroup (Fin 2) K)) [μ.IsHaarMeasure]
      (ν : Measure (diagonal K)) [ν.IsHaarMeasure]
      (ρ : Measure (SpecialLinearGroup (Fin 2) K ⧸ diagonal K)),
    ν {t | ‖t.val.val 0 0‖ = 1} = 1 → IsWeilQuotient K μ ν ρ → SigmaFinite ρ →
      IsWeylIntegral μ ν ρ

/-- Existence of the truncation asymptotic from orbital convergence and Weyl integration. -/
theorem localTruncation_of_weyl (hc : SLTwoConvergenceStatement.{u})
    (hW : IsOrdinaryWeylFamily.{u}) : SLTwoLocalTruncationStatement.{u} := by
  intro K _ _ _ _ _ _ μ _ ζ f₁ f₂ hl₁ hk₁ he₁ hl₂ hk₂ he₂
  obtain ⟨ha, hb⟩ := integrable_kernel_and_diagonal μ hl₁.continuous hl₂.continuous hk₁ he₁ he₂
  refine ⟨ha, hb, fun δ hδ => ?_⟩
  obtain ⟨π⟩ := nonempty_uniformizer K
  obtain ⟨ν, hν, ht, ρ, hw⟩ := exists_normalized_weil μ
  obtain ⟨hσ, he, hf, hv⟩ := integrable_densities_of_convergence μ ν ρ hc ht hw
    π.step_pos π.generates hl₁ hk₁ he₁ hl₂ hk₂ he₂
  exact ⟨_, asymptotic_of_weyl μ ν ρ hw (hW μ ν ρ ht hw hσ) ht π.step_pos π.generates
    hl₁.continuous hl₂.continuous hk₁ he₁ he₂ he hf hv hδ⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
