import Langlands.TraceFormula.Ordinary.LocalTrace.ChamberSpectrum
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalSynthesis
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalCorrection

/-! # Lifting the full rank-one chamber product to paired diagonal tests -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily MeasureTheory Matrix
open scoped ComplexConjugate Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

open WeightedCharacter

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

section Synthesis

variable
  {Z : Subgroup (normOne F)} {ζ : π.central Z →* Circle}
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

local notation "η" => (ζ.comp (π.includeCentral Z))
local notation "T" => (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)))
local notation "P" => (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))

/-- A single Schwartz test realizing a full finite-orbit function. -/
def orbitSynthesis (b : OrbitFunction T Unit) : π.Schwartz ζ :=
  ∑ ρ ∈ b.labels, π.synthesize ν ρ (b.smooth ρ)

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem transform_orbitSynthesis (b : OrbitFunction T Unit) (p : P) :
    π.transform ζ μ (π.orbitSynthesis ν b) (π.characters Z η p) = b.val p := by
  obtain ⟨τ, z⟩ := p
  rw [orbitSynthesis, map_sum, Finset.sum_apply]
  change (∑ ρ ∈ b.labels, π.character (π.synthesize ν ρ (b.smooth ρ)) μ
    (π.characters Z η (τ, z))) = b.val (τ, z)
  simp_rw [π.character_synthesize]
  by_cases h : τ ∈ b.labels
  · simp [h]
  · simp [h, b.outside τ h z]

variable (hR : IsRootSet R) (ha : IsLeviSpace R a)
  (hr : Module.finrank ℝ (relativeSpace R a) = 1)
  (c d : ChamberSpectrum R a (CompactTorus.Param Z (ζ.comp (π.includeCentral Z))) Unit)

/-- The second chamber spectrum includes evaluation on the contragredient with
the conjugate test. The right factors undo the conjugation in `TensorSum.eval`. -/
def chamberLift : TensorSum (π.Schwartz ζ) where
  size := 2
  left := ![π.orbitSynthesis ν (c.weighted hR ha hr), π.orbitSynthesis ν c.plain]
  right := ![π.orbitSynthesis ν d.plain.conjugate,
    π.orbitSynthesis ν (d.weighted hR ha hr).conjugate]

/-- The kernel is prescribed on all pairs of parameters by the common-parameter limit. -/
theorem eval_chamberLift (p q : P) :
    (π.chamberLift ν hR ha hr c d).eval (π.transform ζ μ)
      (π.characters Z η p) (π.characters Z η q) =
      ((c.trace p).pair (d.trace q)).weighted := by
  rw [ChamberTrace.weighted_pair _ _ hR ha hr]
  unfold TensorSum.eval chamberLift
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, π.transform_orbitSynthesis,
    OrbitFunction.conjugate, starRingEnd_self_apply]
  rfl

theorem hasWeight_chamberLift (p q : P) :
    HasWeight R a (familyMul a (c.trace p).chamber (d.trace q).chamber)
      ((π.chamberLift ν hR ha hr c d).eval (π.transform ζ μ)
        (π.characters Z η p) (π.characters Z η q)) := by
  rw [π.eval_chamberLift]
  exact ((c.trace p).pair (d.trace q)).hasWeight hR ha

include μ in
/-- Every finite presentation satisfying the chamber limit on all pairs gives the same
geometric correction. -/
theorem sumOrbital_eq_chamberLift [μ.WeaklyRegular] (hZ : IsClosed (Z : Set (normOne F)))
    (hζ : Continuous ζ) (s : TensorSum (π.Schwartz ζ))
    (hs : ∀ p q : P, HasWeight R a (familyMul a (c.trace p).chamber (d.trace q).chamber)
      (s.eval (π.transform ζ μ) (π.characters Z η p) (π.characters Z η q))) :
    π.sumOrbital s = π.sumOrbital (π.chamberLift ν hR ha hr c d) := by
  apply π.sumOrbital_congr _ μ ν hZ hζ
  funext χ ψ
  obtain ⟨p, rfl⟩ := (π.characters Z η).surjective χ
  obtain ⟨q, rfl⟩ := (π.characters Z η).surjective ψ
  exact (hs p q).unique (π.hasWeight_chamberLift ν μ hR ha hr c d p q) hR ha

/-- The scalar limit required for spectral cancellation uses only the diagonal. -/
theorem sumSpectral_chamberLift (Jt : P → ℂ)
    (hJ : ∀ p, HasWeight R a (familyMul a (c.trace p).chamber (d.trace p).chamber) (Jt p)) :
    Jt = π.sumSpectral (π.chamberLift ν hR ha hr c d) μ := by
  funext p
  exact (hJ p).unique (π.hasWeight_chamberLift ν μ hR ha hr c d p p) hR ha

end Synthesis

section Correction

variable {ζ : π.central ⊥ →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [MeasurableSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [BorelSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [MeasurableSpace (diagonal F ⧸ π.central ⊥)] [BorelSpace (diagonal F ⧸ π.central ⊥)]
  (μ : Measure (normOne F ⧸ (⊥ : Subgroup (normOne F)))) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.WeaklyRegular]
  [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [MeasurableSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "T" => (CompactTorus.Param (⊥ : Subgroup (normOne F)) (ζ.comp (π.includeCentral ⊥)))
local notation "A" => (ENNReal.ofReal π.step⁻¹ • (volume : Measure ℝ))

/-- Given both ambient expansions with proper character expressed as a chamber limit,
the full chamber product determines a geometric correction and kills that character. -/
theorem corrected_trace_chamberLift (hζ : Continuous ζ)
    (dg : Measure G) (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (G ⧸ diagonal F)) (δ : ℝ) (f₁ f₂ : G → ℂ)
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hG : volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F A dg dt dq f₁ f₂)
    (hv : Integrable (volumeOrbital F A dq f₁ f₂) dt)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hr : Module.finrank ℝ (relativeSpace R a) = 1)
    (c d : ChamberSpectrum R a T Unit) (Jt : T × (Unit → Circle) → ℂ)
    (hJ : ∀ p, HasWeight R a (familyMul a (c.trace p).chamber (d.trace p).chamber) (Jt p))
    (disc : ℂ)
    (hS : volumeDistribution F dg dt dq δ f₁ f₂ = disc -
      1 / 2 * ∫ p, Jt p ∂LatticeTorus.orbitMeasure T ν) :
    let s := π.chamberLift ν hR ha hr c d
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    Integrable Jt (LatticeTorus.orbitMeasure T ν) ∧
    π.correctedCharacter s μ Jt = 0 ∧
    ellipticTerm F dg f₁ f₂ -
      1 / 2 * (∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt) = disc := by
  have he := π.sumSpectral_chamberLift ν μ hR ha hr c d Jt hJ
  simpa only [CompactTorus.index_one, Complex.ofReal_one, one_mul] using
    π.corrected_trace _ μ dg dt dq δ f₁ f₂ ν hζ ht hG hv Jt he disc
      (by simpa only [CompactTorus.index_one, Complex.ofReal_one, one_mul] using hS)

end Correction

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
