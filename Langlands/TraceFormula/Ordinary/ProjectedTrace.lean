import Langlands.TraceFormula.Ordinary.TraceFamily
import Langlands.TraceFormula.Ordinary.ScalarCenter
import Langlands.TraceFormula.Ordinary.CentralProjection

/-! # Central projection of weighted traces -/

noncomputable section

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.TraceFamily

universe u v w

variable {H : Type u} [Group H] [TopologicalSpace H] (D : TraceFamily.{u,v,w} H)
    (s : Set (UnitaryClass.{u,v} H)) {Z : Subgroup H}
    (Γ : Subgroup Z) (ζ : Z →* Circle)

/-- Triviality of the ambient actions on the subgroup of rational central elements. -/
def TrivialOn : Prop := ∀ i (γ : Γ) x, (D.term i).ρ γ.val.val x = x

/-- Contributing classes in the required central character. -/
def centralSupport : Set (UnitaryClass.{u,v} H) :=
  {π | π ∈ D.support s ∧ π.HasCharacter ζ}

theorem centralCharacter_trivial (hZ : Z ≤ Subgroup.center H) (hΓ : D.TrivialOn Γ)
    (π : D.support s) (γ : Γ) : π.val.centralCharacter hZ γ = 1 := by
  obtain ⟨i, _, j, hj⟩ := D.occurs π.property.2
  have h := π.val.has_centralCharacter hZ
  rw [← hj] at h ⊢
  exact ((D.term i).model j).character_eq_one
    ((UnitaryClass.ofModel_hasCharacter _ _).mp h) γ (hΓ i γ)

private def centralEquiv (hZ : Z ≤ Subgroup.center H) :
    D.centralSupport s ζ ≃ {π : D.support s // π.val.centralCharacter hZ = ζ} where
  toFun π := ⟨⟨π, π.property.1⟩, (π.val.centralCharacter_eq_iff hZ ζ).mpr π.property.2⟩
  invFun π := ⟨π.val, π.val.property, (π.val.val.centralCharacter_eq_iff hZ ζ).mp π.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]
    (f : C_c(H, ℂ))

theorem trace_translate (hZ : Z ≤ Subgroup.center H) (he : D.Estimated s μ f) (z : Z) :
    D.trace s μ (CentralLift.translate z f) =
      ∑' π : D.support s, (π.val.centralCharacter hZ z : ℂ)⁻¹ *
        (D.coefficient π * π.val.character μ f) := by
  rw [← (D.expansion_support s μ _ (D.estimated_translate s μ f he hZ z)).tsum_eq]
  refine tsum_congr fun π => ?_
  rw [(π.val.character_translate μ f hZ (π.val.has_centralCharacter hZ)
    z (D.traceable s μ f he π)).2, mul_left_comm]

variable [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))

/-- Average the weighted traces on central translates of the lift. -/
def projected : ℂ :=
  CentralProjection.average Γ ν ζ (fun z => D.trace s μ (CentralLift.translate z f))

variable [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure ν]
    (hZ : Z ≤ Subgroup.center H) (hΓ : D.TrivialOn Γ)
    (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1)

include hZ hΓ hν cζ hζ in
/-- Central projection is integrable and selects exactly the specified central character. -/
theorem projected_expansion (he : D.Estimated s μ f) :
    Integrable (fun q : LeftQuotient Γ =>
      D.trace s μ (CentralLift.translate q.out f) * (ζ q.out : ℂ)) ν ∧
    HasSum (fun π : D.centralSupport s ζ => D.coefficient π * π.val.character μ f)
      (D.projected s Γ ζ μ f ν) := by
  let a (π : D.support s) := D.coefficient π * π.val.character μ f
  let χ (π : D.support s) := π.val.centralCharacter hZ
  have ha : Summable a := (D.expansion_support s μ f he).summable
  obtain ⟨hi, hp⟩ := CentralProjection.average_eq_tsum Γ ν ζ χ a hν cζ hζ
    (fun π => π.val.continuous_centralCharacter hZ) (D.centralCharacter_trivial s Γ hZ hΓ)
    ha.norm _ (D.trace_translate s μ f hZ he)
  refine ⟨hi, ?_⟩
  unfold projected
  rw [hp]
  exact ((D.centralEquiv s ζ hZ).hasSum_iff
    (f := fun π : {π : D.support s // χ π = ζ} => a π.val)).mpr
      (ha.subtype {π | χ π = ζ}).hasSum

include hZ hΓ hν cζ hζ in
/-- The same projected sum with zero coefficients included. -/
theorem projected_expansion_all (he : D.Estimated s μ f) :
    HasSum (fun π : {π // π ∈ s ∧ π.HasCharacter ζ} =>
      D.coefficient π * π.val.character μ f) (D.projected s Γ ζ μ f ν) := by
  let S := {π | π ∈ s ∧ π.HasCharacter ζ}
  let e : D.centralSupport s ζ → S := fun π => ⟨π, π.property.1.1, π.property.2⟩
  have hi : Function.Injective e :=
    fun _ _ h => Subtype.ext (congrArg (fun π : S => π.val) h)
  refine (hi.hasSum_iff (f := fun π : S => D.coefficient π * π.val.character μ f)
    (fun π hπ => ?_)).mp (D.projected_expansion s Γ ζ μ f ν hZ hΓ hν cζ hζ he).2
  rw [show D.coefficient π = 0 from by_contra fun hn =>
    hπ ⟨⟨π, ⟨π.property.1, hn⟩, π.property.2⟩, rfl⟩, zero_mul]

variable (μZ : Measure Z) [Measure.IsMulRightInvariant μZ]
    [MeasurableSpace (LeftQuotient Z)] {η : Measure (LeftQuotient Z)}

include hZ hΓ hν cζ hζ in
/-- Two admissible lifts of the same test give equal projected distributions. -/
theorem projected_eq_of_project_eq (hη : IsCompatible Z μ μZ η) {f' : C_c(H, ℂ)}
    (he : D.Estimated s μ f) (he' : D.Estimated s μ f')
    (hf : CentralLift.project μZ ζ f = CentralLift.project μZ ζ f') :
    D.projected s Γ ζ μ f ν = D.projected s Γ ζ μ f' ν := by
  apply (D.projected_expansion s Γ ζ μ f ν hZ hΓ hν cζ hζ he).2.unique
  refine (D.projected_expansion s Γ ζ μ f' ν hZ hΓ hν cζ hζ he').2.congr_fun fun π => ?_
  exact congrArg (D.coefficient π * ·)
    (π.val.character_eq_of_project_eq μ f hZ π.property.2 μZ hη hf).1

end Langlands.TraceFormula.Ordinary.TraceFamily
