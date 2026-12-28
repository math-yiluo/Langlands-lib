import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusAverage
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTransition

/-! # The split geometric term for SL₂ after torus unfolding -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Orbital density with the discriminant included in the product measure integrand. -/
def splitDensity (f₁ f₂ : G → ℂ) (z : diagonal F × Q × Q) : ℂ :=
  (normalizedAbs F (discriminant F z.1) : ℂ) * orbitalDensity f₁ f₂ z.1 z.2

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  (dt : Measure (diagonal F)) (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

/-- The split contribution with the actual torus cutoff, before the Weyl factor. -/
def splitTruncation (f₁ f₂ : G → ℂ) (T : lattice F) : ℂ :=
  ∫ z, splitDensity f₁ f₂ z * orbitalCutoff dt T z.2 ∂dt.prod (dq.prod dq)

variable [SigmaFinite dt] [SigmaFinite dq] {ℓ : ℝ}
  (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
  (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))

local notation "v" => orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume))

include hℓ hΛ hU in
/-- Fubini identifies the integrated constant coefficient with the weighted orbital term. -/
theorem integral_splitDensity_sub (f₁ f₂ : G → ℂ)
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * (v z.2 : ℂ)) (dt.prod (dq.prod dq))) :
    Integrable (weightedOrbital F dq f₁ f₂) dt ∧
    (∫ z, splitDensity f₁ f₂ z ∂dt.prod (dq.prod dq)) -
      (∫ z, splitDensity f₁ f₂ z * (v z.2 : ℂ) ∂dt.prod (dq.prod dq)) =
      ∫ γ, weightedOrbital F dq f₁ f₂ γ ∂dt := by
  let g := fun z => splitDensity f₁ f₂ z - splitDensity f₁ f₂ z * (v z.2 : ℂ)
  have hg : Integrable g (dt.prod (dq.prod dq)) := hf.sub hv
  have he : (fun γ => ∫ q, g (γ, q) ∂dq.prod dq) =ᵐ[dt] weightedOrbital F dq f₁ f₂ := by
    filter_upwards [hg.prod_right_ae] with γ hγ
    rw [integral_prod _ hγ, weightedOrbital, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q₁
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q₂
    simp only [g, splitDensity, orbitalWeight, orbitalDensity, constantWeight_eq hℓ hΛ hU,
      mul_sub, mul_one, mul_assoc]
  refine ⟨hg.integral_prod_left.congr he, ?_⟩
  rw [← integral_sub hf hv]
  exact (integral_prod g hg).trans (integral_congr_ae he)

variable [BorelSpace (SpecialLinearGroup (Fin 2) F)] [SecondCountableTopology F]
  [dt.IsMulLeftInvariant] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include hℓ hΛ hU ht in
/-- The constant term after integrating in both orbital variables and over the torus.
Absolute convergence is required for the densities with weights `1` and `v`. -/
theorem splitTruncation_hasConstantTerm (f₁ f₂ : G → ℂ)
    (hf : Integrable (splitDensity f₁ f₂) (dt.prod (dq.prod dq)))
    (hv : Integrable (fun z => splitDensity f₁ f₂ z * (v z.2 : ℂ)) (dt.prod (dq.prod dq)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    (∀ T, Integrable (fun z => splitDensity f₁ f₂ z * orbitalCutoff dt T z.2)
      (dt.prod (dq.prod dq))) ∧
    Integrable (weightedOrbital F dq f₁ f₂) dt ∧
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (splitTruncation dt dq f₁ f₂) (∫ γ, weightedOrbital F dq f₁ f₂ γ ∂dt) := by
  obtain ⟨hi, he⟩ := integral_splitDensity_sub dt dq hℓ hΛ hU f₁ f₂ hf hv
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))
  have : SecondCountableTopology G :=
    SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  obtain ⟨hi', hc⟩ := orbitalCutoff_hasConstantTerm dt ht hℓ hΛ
    (p := fun z : diagonal F × Q × Q => z.2) continuous_snd hf hv hδ hδ'
  rw [← he]
  exact ⟨hi', hi, hc⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
