import Langlands.TraceFormula.Ordinary.ProjectedTrace

/-! # Regrouping discrete traces over disjoint spectral selections -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

universe u v w r

variable {H : Type u} [Group H] [TopologicalSpace H]
    {s t : Set (UnitaryClass.{u,v} H)} {I : Type r}

/-- Disjoint selections inside a given spectrum. Coverage depends on the test. -/
structure SpectralSlices (s : Set (UnitaryClass.{u,v} H)) (I : Type r) where
  classes : I → Set (UnitaryClass.{u,v} H)
  subset : ∀ i, classes i ⊆ s
  unique : ∀ {i j π}, π ∈ classes i → π ∈ classes j → i = j

namespace SpectralSlices

variable (S : SpectralSlices s I)

/-- Restrict both the whole spectrum and the individual selections. -/
def restrict (p : UnitaryClass.{u,v} H → Prop) : SpectralSlices {π | π ∈ s ∧ p π} I where
  classes i := {π | π ∈ S.classes i ∧ p π}
  subset i _ h := ⟨S.subset i h.1, h.2⟩
  unique h h' := S.unique h.1 h'.1

theorem hasSum (a : UnitaryClass.{u,v} H → ℂ) (b : I → ℂ) (z : ℂ)
    (hs : HasSum (fun π : s => a π) z)
    (hi : ∀ i, HasSum (fun π : S.classes i => a π) (b i))
    (hc : ∀ π ∈ s, a π ≠ 0 → ∃ i, π ∈ S.classes i) : HasSum b z := by
  let e : (Σ i, S.classes i) → s := fun j => ⟨j.2.val, S.subset j.1 j.2.property⟩
  have he : Function.Injective e := by
    rintro ⟨i, π, hπ⟩ ⟨j, τ, hτ⟩ h
    have eq : π = τ := congrArg Subtype.val h
    subst τ
    cases S.unique hπ hτ
    rfl
  have hz (π : s) (hπ : π ∉ Set.range e) : a π = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := hc π π.property hn
    exact hπ ⟨⟨i, π, hi⟩, rfl⟩
  exact ((he.hasSum_iff (f := fun π : s => a π) hz).mpr hs).sigma hi

end SpectralSlices

theorem TraceTerm.selectedSpan_mono (D : TraceTerm.{u,v} H) (h : t ⊆ s) :
    selectedSpan (D.parts t) ≤ selectedSpan (D.parts s) := by
  refine Submodule.topologicalClosure_mono (iSup_le fun i => ?_)
  exact le_iSup (fun j : D.parts s => j.val.val) ⟨i.val, h i.property⟩

namespace TraceFamily

variable (D : TraceFamily.{u,v,w} H) [MeasurableSpace H] (dg : Measure H) (f : C_c(H, ℂ))

theorem estimated_mono (he : D.Estimated s dg f) (h : t ⊆ s) : D.Estimated t dg f := by
  intro i
  obtain ⟨a, d, B, C, hB, hC, ha, hd, hb, hc⟩ := he i
  have le (n : ℕ) : translateSpace (D.term i).ρ (selectedSpan ((D.term i).parts t)) (a n) ≤
      translateSpace (D.term i).ρ (selectedSpan ((D.term i).parts s)) (a n) :=
    fun _ hx => ⟨(D.term i).selectedSpan_mono h hx.1, hx.2⟩
  refine ⟨a, d, B, C, hB, hC, ha, fun n => ?_, fun n => ?_, hc⟩
  · let := hd n
    exact Submodule.finiteDimensional_of_le (le n)
  · let := hd n
    exact (Nat.cast_le.mpr (Submodule.finrank_mono (le n))).trans (hb n)

variable [BorelSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
    [IsFiniteMeasureOnCompacts dg] [Measure.IsMulLeftInvariant dg]

theorem trace_slices (S : SpectralSlices s I) (he : D.Estimated s dg f)
    (hc : ∀ π ∈ D.support s, π.character dg f ≠ 0 → ∃ i, π ∈ S.classes i) :
    HasSum (fun i => D.trace (S.classes i) dg f) (D.trace s dg f) := by
  refine S.hasSum (fun π => D.coefficient π * π.character dg f) _ _
    (D.expansion s dg f he)
    (fun i => D.expansion _ dg f (D.estimated_mono dg f he (S.subset i))) ?_
  intro π hπ hn
  exact hc π ⟨hπ, left_ne_zero_of_mul hn⟩ (right_ne_zero_of_mul hn)

variable {Z : Subgroup H} (Γ : Subgroup Z) (ζ : Z →* Circle)
    [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))
    [BorelSpace (LeftQuotient Γ)] [IsProbabilityMeasure ν]
    (hZ : Z ≤ Subgroup.center H) (hΓ : D.TrivialOn Γ)
    (hν : ∀ g : Z, MeasurePreserving (rightTranslate Γ g) ν ν)
    (cζ : Continuous ζ) (hζ : ∀ γ : Γ, ζ γ = 1)

include hZ hΓ hν cζ hζ in
theorem projected_eq_trace (he : D.Estimated s dg f) :
    D.projected s Γ ζ dg f ν = D.trace {π | π ∈ s ∧ π.HasCharacter ζ} dg f :=
  (D.projected_expansion_all s Γ ζ dg f ν hZ hΓ hν cζ hζ he).unique
    (D.expansion _ dg f (D.estimated_mono dg f he (fun _ h => h.1)))

include hZ hΓ hν cζ hζ in
theorem projected_slices (S : SpectralSlices s I) (he : D.Estimated s dg f)
    (hc : ∀ π ∈ D.centralSupport s ζ, π.character dg f ≠ 0 → ∃ i, π ∈ S.classes i) :
    HasSum (fun i => D.projected (S.classes i) Γ ζ dg f ν) (D.projected s Γ ζ dg f ν) := by
  refine (S.restrict (fun π => π.HasCharacter ζ)).hasSum
    (fun π => D.coefficient π * π.character dg f) _ _
    (D.projected_expansion_all s Γ ζ dg f ν hZ hΓ hν cζ hζ he)
    (fun i => D.projected_expansion_all _ Γ ζ dg f ν hZ hΓ hν cζ hζ
      (D.estimated_mono dg f he (S.subset i))) ?_
  intro π hπ hn
  obtain ⟨i, hi⟩ := hc π ⟨⟨hπ.1, left_ne_zero_of_mul hn⟩, hπ.2⟩ (right_ne_zero_of_mul hn)
  exact ⟨i, hi, hπ.2⟩

end TraceFamily
end Langlands.TraceFormula.Ordinary
