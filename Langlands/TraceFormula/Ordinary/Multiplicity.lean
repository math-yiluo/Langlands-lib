import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.TraceFormula.TwistedDiscrete.IdentityTwistProof
import Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

/-! # The ordinary multiplicity operator and the contribution of one isotypic part -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.UnitaryModel

open TwistedDiscrete L2Factorization

variable {H : Type*} [Group H] [TopologicalSpace H] (M : UnitaryModel H)
    (U : M.E ≃ₗᵢ[ℂ] M.E) (hU : ∀ g x, M.ρ g (U x) = U (M.ρ g x))

include hU in
theorem covariant : TwistCovariant M.ρ (MulEquiv.refl H) 1 U := by
  intro g x
  simp [hU]

/-- Action on the multiplicity space of the selected irreducible. -/
def multiplicityOperator : multiplicity M.isometry M.P →L[ℂ] multiplicity M.isometry M.P :=
  twistedMultiplicityOperator M.isometry (M.covariant U hU) M.P (LinearIsometryEquiv.refl ℂ _)
    (isTwistedSelfIntertwiner_refl M.ρ M.P.space)

theorem multiplicityOperator_apply (m : multiplicity M.isometry M.P) :
    (M.multiplicityOperator U hU m : M.E) = U m := by
  rw [multiplicityOperator, twistedMultiplicityOperator_apply]
  exact congrArg U (lift_apply_w₀ (boundedAction M.ρ M.isometry) ⊤ M.P.space
    (M.P.invariant M.isometry) (boundedAction_inner M.isometry) (M.P.minimal M.isometry)
    M.P.point M.P.norm_point m)

/-- Coefficient of the irreducible for this commuting unitary, before Weyl weighting. -/
def multiplicityTrace : ℂ := operatorTrace (M.multiplicityOperator U hU)

/-- The identity gives the dimension of the multiplicity space. -/
theorem multiplicityTrace_refl :
    M.multiplicityTrace (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) =
      (Module.finrank ℂ (multiplicity M.isometry M.P) : ℂ) := by
  unfold multiplicityTrace multiplicityOperator
  rw [twistedMultiplicityOperator_refl, operatorTrace_id_eq_finrank]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))

/-- Integrated action in the ambient representation, before any compression. -/
def ambient : M.E →L[ℂ] M.E :=
  integratedOperator μ M.isometry (fun x => (M.continuous x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

theorem ambient_bicommutant : IsInBicommutant M.ρ (M.ambient μ f) :=
  SelectedTrace.action_bicommutant M.ρ M.isometry μ
    (fun x => (M.continuous x).aestronglyMeasurable) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

/-- The operator whose trace gives the isotypic contribution of the intertwining term. -/
def isotypicOperator : isotypicPart M.ρ M.isometry M.P.space →L[ℂ]
    isotypicPart M.ρ M.isometry M.P.space :=
  summandCompression _ (M.ambient μ f ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem factors (ht : IsTraceClass (M.isotypicOperator U μ f)) :
    IsTraceClass (M.integrated μ f) ∧
    (M.integrated μ f ≠ 0 → IsTraceClass (M.multiplicityOperator U hU)) ∧
    operatorTrace (M.isotypicOperator U μ f) =
      operatorTrace (M.integrated μ f) * M.multiplicityTrace U hU := by
  have hcomp : summandCompression M.P.space (M.ambient μ f) ∘L
      (LinearIsometryEquiv.refl ℂ M.P.space).toContinuousLinearEquiv.toContinuousLinearMap =
        M.integrated μ f := by
    ext x : 1
    rfl
  have h := fixedIsotypicTrace M.ρ M.isometry (MulEquiv.refl H) 1 U (M.covariant U hU)
    (M.ambient μ f) (M.ambient_bicommutant μ f) M.P (LinearIsometryEquiv.refl ℂ M.P.space)
    (isTwistedSelfIntertwiner_refl M.ρ M.P.space) ht
  rw [hcomp] at h
  exact h

include hU in
theorem integrated_traceClass (ht : IsTraceClass (M.isotypicOperator U μ f)) :
    IsTraceClass (M.integrated μ f) :=
  (M.factors U hU μ f ht).1

theorem multiplicityOperator_traceClass (ht : IsTraceClass (M.isotypicOperator U μ f))
    (hne : M.integrated μ f ≠ 0) : IsTraceClass (M.multiplicityOperator U hU) :=
  (M.factors U hU μ f ht).2.1 hne

/-- The isotypic trace is a coefficient times the character on the unitary class. -/
theorem isotypicTrace_eq (ht : IsTraceClass (M.isotypicOperator U μ f)) :
    (UnitaryClass.ofModel M).Traceable μ f ∧
    operatorTrace (M.isotypicOperator U μ f) =
      M.multiplicityTrace U hU * (UnitaryClass.ofModel M).character μ f := by
  obtain ⟨hc, he⟩ := UnitaryClass.character_ofModel M μ f (M.integrated_traceClass U hU μ f ht)
  refine ⟨hc, ?_⟩
  rw [he, mul_comm]
  exact (M.factors U hU μ f ht).2.2

/-- The main summand has the untwisted multiplicity coefficient. -/
theorem mainTrace_eq (ht : IsTraceClass (M.isotypicOperator (LinearIsometryEquiv.refl ℂ _) μ f)) :
    operatorTrace (M.isotypicOperator (LinearIsometryEquiv.refl ℂ _) μ f) =
      (Module.finrank ℂ (multiplicity M.isometry M.P) : ℂ) *
        (UnitaryClass.ofModel M).character μ f := by
  rw [(M.isotypicTrace_eq _ (fun _ _ => rfl) μ f ht).2, M.multiplicityTrace_refl]

end Langlands.TraceFormula.Ordinary.UnitaryModel
