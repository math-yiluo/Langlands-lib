import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalSum
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTransition
import Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorusInvariant

/-! # The proper Levi correction in the local formula for SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexConjugate

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {ζ : π.central ⊥ →* Circle}
  (s : TensorSum (π.Schwartz ζ))
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [MeasurableSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [BorelSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [MeasurableSpace (diagonal F ⧸ π.central ⊥)] [BorelSpace (diagonal F ⧸ π.central ⊥)]
  (μ : Measure (normOne F ⧸ (⊥ : Subgroup (normOne F)))) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (δ : ℝ)
  (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ)

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "P" => (CompactTorus.Param (⊥ : Subgroup (normOne F))
  (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))
local notation "A" => (ENNReal.ofReal π.step⁻¹ • (volume : Measure ℝ))

/-- The rank-one recursion with a given torus test representing the proper Levi image. -/
def correctedDistribution : ℂ :=
  volumeDistribution F dg dt dq δ f₁ f₂ + 1 / 2 * π.sumDistribution s μ

/-- Subtract the value on the group diagonal of the same torus test. -/
def correctedOrbital (γ : diagonal F) : ℂ :=
  volumeOrbital F A dq f₁ f₂ γ - π.sumOrbital s γ

theorem corrected_geometric (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hG : volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F A dg dt dq f₁ f₂)
    (hv : Integrable (volumeOrbital F A dq f₁ f₂) dt) :
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    π.correctedDistribution s μ dg dt dq δ f₁ f₂ = ellipticTerm F dg f₁ f₂ -
      1 / 2 * ∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt := by
  obtain ⟨hi, he⟩ := π.sumDistribution_regular s μ dt ht
  refine ⟨hv.sub hi, ?_⟩
  rw [correctedDistribution, he, hG, volumeGeometricSide_regular]
  simp only [correctedOrbital, integral_sub hv.integrableOn hi.integrableOn]
  ring

/-- Application to Hecke tests, conditional on the geometric volume and convergence statements. -/
theorem corrected_geometric_hecke [CharZero F] [dg.IsHaarMeasure]
    (hG : SLTwoVolumeExpansionStatement.{u}) (hc : SLTwoConvergenceStatement.{u})
    (ω : Subgroup.center G →* Circle) (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hq : IsWeilQuotient F dg dt dq)
    (hl₁ : IsLocallyConstant f₁) (hk₁ : HasCompactSupport f₁)
    (he₁ : IsEquivariant (Subgroup.center G) ω f₁)
    (hl₂ : IsLocallyConstant f₂) (hk₂ : HasCompactSupport f₂)
    (he₂ : IsEquivariant (Subgroup.center G) ω f₂) (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    π.correctedDistribution s μ dg dt dq δ f₁ f₂ = ellipticTerm F dg f₁ f₂ -
      1 / 2 * ∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt := by
  obtain ⟨_, _, _, _, _, hv, _⟩ := hc dg dt dq ω f₁ f₂ π.step ht hq π.step_pos π.generates
    hl₁ hk₁ he₁ hl₂ hk₂ he₂
  exact π.corrected_geometric s μ dg dt dq δ f₁ f₂ ht
    (hG dg dt dq ω f₁ f₂ δ π.step ht hq π.step_pos π.generates hl₁ hk₁ he₁ hl₂ hk₂ he₂ hδ hδ') hv

variable [μ.WeaklyRegular] (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] (hζ : Continuous ζ)

include ν hζ in
theorem corrected_congr (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (t : TensorSum (π.Schwartz ζ)) (he : s.eval (π.transform ζ μ) = t.eval (π.transform ζ μ)) :
    π.correctedOrbital s dq f₁ f₂ = π.correctedOrbital t dq f₁ f₂ ∧
    π.correctedDistribution s μ dg dt dq δ f₁ f₂ = π.correctedDistribution t μ dg dt dq δ f₁ f₂ := by
  have hz : IsClosed ((⊥ : Subgroup (normOne F)) : Set (normOne F)) := isClosed_singleton
  have h := π.sumOrbital_congr s μ ν hz hζ t he
  constructor
  · funext γ
    rw [correctedOrbital, correctedOrbital, h]
  · rw [correctedDistribution, correctedDistribution, (π.sumDistribution_regular s μ dt ht).2,
      (π.sumDistribution_regular t μ dt ht).2, h]

variable [MeasurableSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]

local notation "dP" => LatticeTorus.orbitMeasure (CompactTorus.Param (⊥ : Subgroup (normOne F))
  (ζ.comp (π.includeCentral ⊥))) ν

/-- The proper spectral invariant with a specified ambient weighted character `Jt`. -/
def correctedCharacter (Jt : P → ℂ) (p : P) : ℂ := Jt p - π.sumSpectral s μ p

omit [μ.IsMulLeftInvariant] [μ.WeaklyRegular] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
    [MeasurableSpace P] [BorelSpace P] in
theorem correctedCharacter_zero (Jt : P → ℂ) (hcan : Jt = π.sumSpectral s μ) :
    π.correctedCharacter s μ Jt = 0 := by
  funext p
  rw [correctedCharacter, hcan, sub_self, Pi.zero_apply]

omit [BorelSpace G] [dt.IsHaarMeasure] in
include hζ in
theorem corrected_spectral (Jt : P → ℂ) (hcan : Jt = π.sumSpectral s μ) (disc : ℂ)
    (hS : volumeDistribution F dg dt dq δ f₁ f₂ = disc -
      1 / 2 * ∫ p, (CompactTorus.rData P).index p * Jt p ∂dP) :
    Integrable (fun p => (CompactTorus.rData P).index p * Jt p) dP ∧
    π.correctedDistribution s μ dg dt dq δ f₁ f₂ = disc := by
  have hz : IsClosed ((⊥ : Subgroup (normOne F)) : Set (normOne F)) := isClosed_singleton
  obtain ⟨hi, he⟩ := π.sumDistribution_spectral s μ ν hz hζ
  simp only [CompactTorus.index_one, Complex.ofReal_one, one_mul, hcan] at hS ⊢
  exact ⟨hi, by rw [correctedDistribution, hS, he, sub_add_cancel]⟩

include hζ in
/-- Given both noninvariant expansions and a canonical torus lift, the two corrected
expressions coincide. The two proper densities are integrable. -/
theorem corrected_trace (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hG : volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F A dg dt dq f₁ f₂)
    (hv : Integrable (volumeOrbital F A dq f₁ f₂) dt)
    (Jt : P → ℂ) (hcan : Jt = π.sumSpectral s μ) (disc : ℂ)
    (hS : volumeDistribution F dg dt dq δ f₁ f₂ = disc -
      1 / 2 * ∫ p, (CompactTorus.rData P).index p * Jt p ∂dP) :
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    Integrable (fun p => (CompactTorus.rData P).index p * Jt p) dP ∧
    π.correctedCharacter s μ Jt = 0 ∧
    ellipticTerm F dg f₁ f₂ -
      1 / 2 * (∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt) = disc := by
  obtain ⟨hi, hg⟩ := π.corrected_geometric s μ dg dt dq δ f₁ f₂ ht hG hv
  obtain ⟨hj, hs⟩ := π.corrected_spectral s μ dg dt dq δ f₁ f₂ ν hζ Jt hcan disc hS
  exact ⟨hi, hj, π.correctedCharacter_zero s μ Jt hcan, hg.symm.trans hs⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
