import Langlands.TraceFormula.SplitOrbitalMatching

/-!
# Transfer of the coset condition through matching of unit orbital integrals

Let `U ⊆ X` and `U' ⊆ Y` be compact open subgroups, `δ ∈ U` with `θ(U) ⊆ U`, and `γ ∈ U'` with
the coset condition for `U'` at `γ` (identity twist).  Let `ψ` identify the twisted centralizer
of `δ` with the centralizer of `γ`, matching `C ∩ U` with `C' ∩ U'`.  If the orbital integrals
of the indicators of `U` and `U'` agree for compatible quotient measures attached to `(μ, mC)`
and `(μ', ψ_* mC)` with `μ(U) = μ'(U')`, then the coset condition holds for `U` at `δ`.
See `UnitCosetTransfer.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration
open scoped ENNReal

set_option linter.unusedSectionVars false

universe u

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

variable {X Y : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
  [LocallyCompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

attribute [local instance] isMulRightInvariant_map

/-- **The coset condition from matching of unit orbital integrals.** -/
theorem isTwistedCosetCondition_of_unit_matching
    (θ : X →* X) (hθc : Continuous θ) (δ : X) (U : OpenSubgroup X) (hU : IsCompact (U : Set X))
    (hθU : ∀ k ∈ U, θ k ∈ U) (hδU : δ ∈ U)
    (γ : Y) (U' : OpenSubgroup Y) (hU' : IsCompact (U' : Set Y)) (hγU' : γ ∈ U')
    (hcoset' : IsTwistedCosetCondition (MonoidHom.id Y) γ (U' : Set Y))
    (ψ : twistedCentralizer θ δ ≃ₜ* twistedCentralizer (MonoidHom.id Y) γ)
    (hψU : ∀ c, ((ψ c : Y) ∈ U') ↔ ((c : X) ∈ U))
    (μ : Measure X) [IsHaarMeasure μ] [IsMulRightInvariant μ]
    (μ' : Measure Y) [IsHaarMeasure μ'] [IsMulRightInvariant μ']
    (hμ : μ (U : Set X) = μ' (U' : Set Y))
    (mC : Measure (twistedCentralizer θ δ)) [IsHaarMeasure mC] [IsMulRightInvariant mC]
    (hmatch : ∀ (ν₁ : Measure (LeftQuotient (twistedCentralizer θ δ)))
      (ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id Y) γ))),
      IsCompatible _ μ mC ν₁ → IsCompatible _ μ' (Measure.map ψ mC) ν₂ →
      twistedOrbitalIntegral θ δ ν₁ ((U : Set X).indicator fun _ => (1 : ℂ)) =
        orbitalIntegral γ ν₂ ((U' : Set Y).indicator fun _ => (1 : ℂ))) :
    IsTwistedCosetCondition θ δ (U : Set X) := by
  have hC : IsClosed (twistedCentralizer θ δ : Set X) := isClosed_twistedCentralizer θ hθc δ
  have hC' : IsClosed (twistedCentralizer (MonoidHom.id Y) γ : Set Y) :=
    isClosed_twistedCentralizer (MonoidHom.id Y) continuous_id γ
  have := hC.locallyCompactSpace
  have := hC'.locallyCompactSpace
  have : (Measure.map ψ mC).IsHaarMeasure := ψ.isHaarMeasure_map mC
  have : μ.Regular := regular_of_isHaarMeasure μ
  have : μ'.Regular := regular_of_isHaarMeasure μ'
  have : mC.Regular := regular_of_isHaarMeasure mC
  have : (Measure.map ψ mC).Regular := regular_of_isHaarMeasure _
  obtain ⟨ν₁, hν₁⟩ := compatibleMeasureExists (twistedCentralizer θ δ) hC μ mC
  obtain ⟨ν₂, hν₂⟩ := compatibleMeasureExists (twistedCentralizer (MonoidHom.id Y) γ) hC' μ'
    (Measure.map ψ mC)
  have h := hmatch ν₁ ν₂ hν₁ hν₂
  have hO := twistedOrbitalIntegral_unit_of_coset (MonoidHom.id Y) continuous_id γ U' hU'
    (fun k hk => hk) hγU' μ' (Measure.map ψ mC) ν₂ hν₂ hcoset'
  have hmass : (Measure.map ψ mC) (Subtype.val ⁻¹' (U' : Set Y)) =
      mC (Subtype.val ⁻¹' (U : Set X)) := by
    have hψm : Measurable (ψ : twistedCentralizer θ δ → twistedCentralizer (MonoidHom.id Y) γ) :=
      ψ.continuous.measurable
    have hmeas : MeasurableSet (Subtype.val ⁻¹' (U' : Set Y) :
        Set (twistedCentralizer (MonoidHom.id Y) γ)) :=
      (U'.isOpen.preimage continuous_subtype_val).measurableSet
    rw [Measure.map_apply hψm hmeas]
    congr 1
    ext c
    exact hψU c
  rw [hmass, ← hμ] at hO
  exact coset_of_twistedOrbitalIntegral_unit θ hθc δ U hU hθU hδU μ mC ν₁ hν₁ (h.trans hO)

end Langlands.TraceFormula
