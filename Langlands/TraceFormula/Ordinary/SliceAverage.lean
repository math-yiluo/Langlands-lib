import Langlands.TraceFormula.Ordinary.SpectralSlices

/-! # Averaging the sum of translated traces over a disjoint family of selections -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

universe u v w r

variable {H : Type u} [Group H] [TopologicalSpace H]
    {s : Set (UnitaryClass.{u,v} H)} {I : Type r}

namespace SpectralSlices

variable (S : SpectralSlices s I)

/-- The part of the original spectrum covered by the selections. -/
def covered : Set (UnitaryClass.{u,v} H) := {π | ∃ i, π ∈ S.classes i}

theorem covered_subset : S.covered ⊆ s := by
  rintro π ⟨i, hi⟩
  exact S.subset i hi

/-- The same disjoint selections viewed as a partition of their union. -/
def partition : SpectralSlices S.covered I where
  classes := S.classes
  subset i _ h := ⟨i, h⟩
  unique := S.unique

end SpectralSlices

namespace TraceFamily

variable (D : TraceFamily.{u,v,w} H) [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [IsTopologicalGroup H]
    (dg : Measure H) [IsFiniteMeasureOnCompacts dg] [Measure.IsMulLeftInvariant dg]
    (f : C_c(H, ℂ)) (S : SpectralSlices s I) {Z : Subgroup H}

theorem translated_slices (he : D.Estimated s dg f) (hZ : Z ≤ Subgroup.center H) (z : Z) :
    HasSum (fun i => D.trace (S.classes i) dg (CentralLift.translate z f))
      (D.trace S.covered dg (CentralLift.translate z f)) :=
  D.trace_slices dg _ S.partition
    (D.estimated_translate _ dg f (D.estimated_mono dg f he S.covered_subset) hZ z)
    (fun _ hπ _ => hπ.1)

variable (Γ : Subgroup Z) (ζ : Z →* Circle) [MeasurableSpace (LeftQuotient Γ)]
    (dq : Measure (LeftQuotient Γ)) [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure dq]
    (hZ : Z ≤ Subgroup.center H) (hΓ : D.TrivialOn Γ)
    (hq : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) dq dq)
    (cζ : Continuous ζ) (hζ : ∀ z : Γ, ζ z = 1)

include hZ hΓ hq cζ hζ in
/-- Average the translated series even when the slices cover the nonzero
contributions only after central projection. -/
theorem average_slices (he : D.Estimated s dg f)
    (hc : ∀ π ∈ D.centralSupport s ζ, π.character dg f ≠ 0 → ∃ i, π ∈ S.classes i) :
    Integrable (fun q : LeftQuotient Γ =>
      (∑' i, D.trace (S.classes i) dg (CentralLift.translate q.out f)) * (ζ q.out : ℂ)) dq ∧
    CentralProjection.average Γ dq ζ
      (fun z => ∑' i, D.trace (S.classes i) dg (CentralLift.translate z f)) =
        D.projected s Γ ζ dg f dq := by
  have hu := D.estimated_mono dg f he S.covered_subset
  have eq (z : Z) := (D.translated_slices dg f S he hZ z).tsum_eq
  simp only [eq]
  refine ⟨(D.projected_expansion S.covered Γ ζ dg f dq hZ hΓ hq cζ hζ hu).1, ?_⟩
  exact (D.projected_slices dg f Γ ζ dq hZ hΓ hq cζ hζ S.partition hu
    (fun _ hπ _ => hπ.1.1)).unique
    (D.projected_slices dg f Γ ζ dq hZ hΓ hq cζ hζ S he hc)

end TraceFamily
end Langlands.TraceFormula.Ordinary
