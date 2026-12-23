import Langlands.TraceFormula.Ordinary.ProjectedTrace

/-! # Central projection before collecting the terms of a trace family -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe u v w

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (s : Set (UnitaryClass.{u,v} H)) {Z : Subgroup H}
    (Γ : Subgroup Z) (ζ : Z →* Circle)
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))
    [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))

/-- Central average of one unweighted trace, with the same quotient and character
as for the entire family. -/
def TraceTerm.projected (T : TraceTerm.{u,v} H) : ℂ :=
  CentralProjection.average Γ ν ζ (fun z => T.trace s μ (CentralLift.translate z f))

namespace TraceFamily

variable (D : TraceFamily.{u,v,w} H) [Measure.IsMulLeftInvariant μ]
    [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure ν]
    (hZ : Z ≤ Subgroup.center H) (hΓ : D.TrivialOn Γ)
    (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1)

include hZ hΓ hν cζ hζ

/-- Each unweighted term is separately integrable and has its own character
expansion, even for classes which disappear on collecting the coefficients. -/
theorem term_projection (he : D.Estimated s μ f) (i : D.ι) :
    Integrable (fun q : LeftQuotient Γ =>
      (D.term i).trace s μ (CentralLift.translate q.out f) * (ζ q.out : ℂ)) ν ∧
    HasSum (fun π : {π // π ∈ s ∧ π.HasCharacter ζ} =>
      (D.term i).coefficient π * π.val.character μ f) ((D.term i).projected s Γ ζ μ f ν) := by
  let T : TraceFamily.{u,v,0} H :=
    { «ι» := Unit, term := fun _ => D.term i, weight := fun _ => 1 }
  have ht : T.TrivialOn Γ := fun _ => hΓ i
  have he' : T.Estimated s μ f := fun _ => he i
  constructor
  · simpa only [trace, T, Fintype.sum_unique, one_mul] using
      (T.projected_expansion s Γ ζ μ f ν hZ ht hν cζ hζ he').1
  · simpa only [coefficient, projected, TraceTerm.projected, trace, T, Fintype.sum_unique,
      one_mul] using T.projected_expansion_all s Γ ζ μ f ν hZ ht hν cζ hζ he'

/-- The quotient integral distributes over the weighted family. -/
theorem projected_eq_sum (he : D.Estimated s μ f) :
    D.projected s Γ ζ μ f ν = ∑ i, D.weight i * (D.term i).projected s Γ ζ μ f ν := by
  have hi (i : D.ι) := (D.term_projection s Γ ζ μ f ν hZ hΓ hν cζ hζ he i).1
  simp only [projected, CentralProjection.average, trace, Finset.sum_mul, mul_assoc,
    TraceTerm.projected]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (D.weight i))]
  simp only [integral_const_mul]

end TraceFamily
end Langlands.TraceFormula.Ordinary
