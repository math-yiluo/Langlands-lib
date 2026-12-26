import Langlands.TraceFormula.Ordinary.LocalTrace.ConstantTermUniqueStatement
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeightComparison
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGeometricStatement
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoVolumeExpansionStatement
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoConvergenceStatement
import Mathlib.MeasureTheory.Integral.Prod

/-! # From the lattice expansion to the volume expansion for `SL₂`

The diagonal orbital integrands in Arthur's *A local trace formula* (1991),
Proposition 6.1 and (12.2), are compared before integrating over the torus.
The unweighted term cancels the correction in `volumeDistribution`. -/

noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory ComplexConjugate

universe u
namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Orbital

variable {F : Type u} [NormedField F]

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The product of the two tests on the diagonal conjugacy orbit, in quotient
coordinates, before inserting the discriminant or the weight. -/
def orbitalDensity (f₁ f₂ : G → ℂ) (γ : diagonal F) (p : Q × Q) : ℂ :=
  f₁ (p.1.out * γ * p.1.out⁻¹) * conj (f₂ (p.2.out * γ * p.2.out⁻¹))

/-- The density of the double integral in (12.2) for the measure `μa` on the height line. -/
def volumeDensity (μa : Measure ℝ) (f₁ f₂ : G → ℂ) (γ : diagonal F) (p : Q × Q) : ℂ :=
  orbitalDensity f₁ f₂ γ p * (volumeWeight F μa p.1.out⁻¹ p.2.out⁻¹ : ℂ)

variable {ℓ : ℝ}

/-- Uniqueness for the upper chamber at the scale used by `constantWeight`. -/
theorem uniqueConstantTerm_lattice (hu : UniqueConstantTermStatement.{0,0})
    (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ) :
    UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1) := by
  apply hu
  · right
    rw [hΛ]
    refine ⟨inferInstance, eq_top_iff.mpr (fun x _ => ?_)⟩
    have hm : ℓ ∈ Submodule.span ℝ (AddSubgroup.zmultiples ℓ : Set ℝ) :=
      Submodule.subset_span (AddSubgroup.mem_zmultiples _)
    simpa [smul_eq_mul, hℓ.ne'] using Submodule.smul_mem _ (x / ℓ) hm
  · exact ⟨1, one_ne_zero, fun i => by norm_num [root]⟩

variable [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]

/-- The comparison at each torus element. The factor `|D(γ)|` annihilates singular terms. -/
theorem weightedOrbital_eq_sub (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    (dq : Measure Q) [SigmaFinite dq] (f₁ f₂ : G → ℂ) (γ : diagonal F)
    (hI : discriminant F γ ≠ 0 →
      Integrable (orbitalDensity f₁ f₂ γ) (dq.prod dq) ∧
      Integrable (volumeDensity (ENNReal.ofReal ℓ⁻¹ • volume) f₁ f₂ γ) (dq.prod dq)) :
    weightedOrbital F dq f₁ f₂ γ = orbitalProduct F dq f₁ f₂ γ -
      volumeOrbital F (ENNReal.ofReal ℓ⁻¹ • volume) dq f₁ f₂ γ := by
  by_cases h : discriminant F γ = 0
  · simp [weightedOrbital, orbitalProduct, volumeOrbital, h, normalizedAbs]
  obtain ⟨h₁, hv⟩ := hI h
  unfold weightedOrbital orbitalProduct volumeOrbital
  rw [← mul_sub]
  congr 1
  simpa only [orbitalDensity, volumeDensity, constantWeight_eq hℓ hΛ hU, mul_sub, mul_one]
    using integral_integral_sub h₁ hv

/-- The volume-weighted geometric expansion follows by subtracting the unweighted term.
The hypotheses concern only the two integrands on the right of `weightedOrbital_eq_sub`. -/
theorem volumeDistribution_eq_of_geometric (hℓ : 0 < ℓ)
    (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    (dg : Measure G) (dt : Measure (diagonal F)) (dq : Measure Q) [SigmaFinite dq]
    (f₁ f₂ : G → ℂ) (δ : ℝ)
    (hG : let ν : Measure (G ⧸ Subgroup.center G) := dg.map QuotientGroup.mk
          localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂ =
            geometricSide F dg dt dq f₁ f₂)
    (hI : ∀ γ : diagonal F, discriminant F γ ≠ 0 →
      Integrable (orbitalDensity f₁ f₂ γ) (dq.prod dq) ∧
      Integrable (volumeDensity (ENNReal.ofReal ℓ⁻¹ • volume) f₁ f₂ γ) (dq.prod dq))
    (h₁ : Integrable (orbitalProduct F dq f₁ f₂) dt)
    (hv : Integrable (volumeOrbital F (ENNReal.ofReal ℓ⁻¹ • volume) dq f₁ f₂) dt) :
    volumeDistribution F dg dt dq δ f₁ f₂ =
      volumeGeometricSide F (ENNReal.ofReal ℓ⁻¹ • volume) dg dt dq f₁ f₂ := by
  have he (γ : diagonal F) := weightedOrbital_eq_sub hℓ hΛ hU dq f₁ f₂ γ (hI γ)
  dsimp only at hG
  simp only [volumeDistribution, hG, geometricSide, volumeGeometricSide, he, integral_sub h₁ hv]
  ring

end Orbital

/-- Reduction of the volume expansion on Hecke tests to uniqueness, the geometric
expansion with the lattice weight, and the geometric convergence estimates. -/
theorem volumeExpansion_of_geometric (hu : UniqueConstantTermStatement.{0,0})
    (hg : SLTwoGeometricExpansionStatement.{u}) (hc : SLTwoConvergenceStatement.{u}) :
    SLTwoVolumeExpansionStatement.{u} := by
  intro F _ _ _ _ _ _ dg _ dt _ dq ζ f₁ f₂ δ ℓ ht hq hℓ hΛ hl₁ hk₁ he₁ hl₂ hk₂ he₂ hδ hδ'
  have hG := hg dg dt dq ζ f₁ f₂ δ ht hq hl₁ hk₁ he₁ hl₂ hk₂ he₂ hδ hδ'
  obtain ⟨hσ, _, hI, h₁, _, hv, _⟩ := hc dg dt dq ζ f₁ f₂ ℓ ht hq hℓ hΛ hl₁ hk₁ he₁ hl₂ hk₂ he₂
  apply volumeDistribution_eq_of_geometric hℓ hΛ (uniqueConstantTerm_lattice hu hℓ hΛ)
    dg dt dq f₁ f₂ δ hG _ h₁ hv
  intro γ hγ
  exact ⟨(hI γ hγ).1, (hI γ hγ).2.2⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
