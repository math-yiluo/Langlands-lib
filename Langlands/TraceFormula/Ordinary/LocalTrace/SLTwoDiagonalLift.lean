import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalSynthesis
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalCorrection

/-! # Lifting smooth spectral data on finitely many diagonal twist orbits -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Langlands.Plancherel
open scoped ComplexConjugate Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F)

section Lift

variable {Z : Subgroup (normOne F)} {ζ : π.central Z →* Circle}

local notation "η" => (ζ.comp (π.includeCentral Z))
local notation "T" => (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)))

variable (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  (Jt : CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle) → ℂ)
  (hb : ∀ ρ, IsSmoothFiniteTorusFunction (fun z => Jt (ρ, z)))
  (S : Finset (CompactTorus.Param Z (ζ.comp (π.includeCentral Z))))

private theorem smooth_one : IsSmoothFiniteTorusFunction (fun _ : Unit → Circle => (1 : ℂ)) :=
  contDiff_const

/-- Each summand has the specified left transform and the constant right transform on its orbit. -/
def orbitLift : TensorSum (π.Schwartz ζ) := by
  let e := (Fintype.equivFin ↥S).symm
  exact ⟨Fintype.card ↥S, fun i => π.synthesize ν (e i).val (hb (e i).val),
    fun i => π.synthesize ν (e i).val smooth_one⟩

variable [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (hs : ∀ τ ∉ S, ∀ z, Jt (τ, z) = 0)

include hs in
/-- In the full two-variable image only the compact labels have to agree. -/
theorem eval_orbitLift (τ σ : T) (z w : Unit → Circle) :
    (π.orbitLift ν Jt hb S).eval (π.transform ζ μ)
      (π.characters Z η (τ, z)) (π.characters Z η (σ, w)) =
      if τ = σ then Jt (τ, z) else 0 := by
  let a (ρ : T) := (if τ = ρ then Jt (ρ, z) else 0) * conj (if σ = ρ then (1 : ℂ) else 0)
  trans ∑ ρ : S, a ρ.val
  · unfold TensorSum.eval
    refine Fintype.sum_equiv (Fintype.equivFin S).symm _ _ ?_
    intro i
    let ρ := ((Fintype.equivFin S).symm i).val
    change π.character (π.synthesize ν ρ (hb ρ)) μ (π.characters Z η (τ, z)) *
      conj (π.character (π.synthesize ν ρ smooth_one) μ (π.characters Z η (σ, w))) = a ρ
    rw [π.character_synthesize, π.character_synthesize]
  · rw [Finset.sum_coe_sort]
    by_cases ht : τ ∈ S
    · rw [Finset.sum_eq_single_of_mem τ ht]
      · by_cases h : τ = σ
        · simp [a, h]
        · simp [a, h, Ne.symm h]
      · intro ρ _ h
        simp [a, Ne.symm h]
    · rw [Finset.sum_eq_zero]
      · simp [hs τ ht z]
      · intro ρ h
        simp [a, show τ ≠ ρ by rintro rfl; contradiction]

include hs in
theorem sumSpectral_orbitLift : π.sumSpectral (π.orbitLift ν Jt hb S) μ = Jt := by
  funext ⟨τ, z⟩
  rw [sumSpectral, π.eval_orbitLift ν Jt hb S μ hs, ite_eq_left rfl]

include μ in
theorem sumOrbital_orbitLift_congr [μ.WeaklyRegular] (hZ : IsClosed (Z : Set (normOne F)))
    (hζ : Continuous ζ) (S' : Finset T) (hs : ∀ τ ∉ S, ∀ z, Jt (τ, z) = 0)
    (hs' : ∀ τ ∉ S', ∀ z, Jt (τ, z) = 0) :
    π.sumOrbital (π.orbitLift ν Jt hb S) = π.sumOrbital (π.orbitLift ν Jt hb S') := by
  apply π.sumOrbital_congr _ μ ν hZ hζ
  funext χ ψ
  obtain ⟨⟨τ, z⟩, rfl⟩ := (π.characters Z η).surjective χ
  obtain ⟨⟨σ, w⟩, rfl⟩ := (π.characters Z η).surjective ψ
  rw [π.eval_orbitLift ν Jt hb S μ hs, π.eval_orbitLift ν Jt hb S' μ hs']

end Lift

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

/-- A concrete correction from the diagonal spectral data alone, using the two-variable
extension of `eval_orbitLift`. Both ambient noninvariant expansions are hypotheses. -/
theorem corrected_trace_orbitLift (hζ : Continuous ζ)
    (dg : Measure G) (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (G ⧸ diagonal F)) (δ : ℝ) (f₁ f₂ : G → ℂ)
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hG : volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F A dg dt dq f₁ f₂)
    (hv : Integrable (volumeOrbital F A dq f₁ f₂) dt)
    (Jt : T × (Unit → Circle) → ℂ)
    (hb : ∀ ρ, IsSmoothFiniteTorusFunction (fun z => Jt (ρ, z)))
    (S : Finset T) (hs : ∀ τ ∉ S, ∀ z, Jt (τ, z) = 0) (disc : ℂ)
    (hS : volumeDistribution F dg dt dq δ f₁ f₂ = disc -
      1 / 2 * ∫ p, Jt p ∂LatticeTorus.orbitMeasure T ν) :
    let s := π.orbitLift ν Jt hb S
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    Integrable Jt (LatticeTorus.orbitMeasure T ν) ∧
    π.correctedCharacter s μ Jt = 0 ∧
    ellipticTerm F dg f₁ f₂ -
      1 / 2 * (∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt) = disc := by
  have he := (π.sumSpectral_orbitLift ν Jt hb S μ hs).symm
  simpa only [CompactTorus.index_one, Complex.ofReal_one, one_mul] using
    π.corrected_trace _ μ dg dt dq δ f₁ f₂ ν hζ ht hG hv Jt he disc
      (by simpa only [CompactTorus.index_one, Complex.ofReal_one, one_mul] using hS)

end Correction

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
