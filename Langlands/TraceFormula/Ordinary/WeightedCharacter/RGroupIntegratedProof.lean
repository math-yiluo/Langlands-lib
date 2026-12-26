import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupIntegrated
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupResolutionProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupTraceProof

/-! # Integrated operators, constituent characters and compatible central lifts -/

noncomputable section

universe u v w

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {G : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)}
  (q : Packet Z χ ρ R) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f : C_c(G, ℂ))

private theorem integrated_apply (x : H) :
    q.integrated μ f x = ∫ g, f g • ρ g x ∂μ := by
  rw [Packet.integrated, TwistedDiscrete.integratedOperator_apply]

private theorem integrated_commute (B : IntertwiningBasis Z χ ρ R) (r : E) :
    Commute (q.integrated μ f) (R r) := by
  change (q.integrated μ f).comp (R r) = (R r).comp (q.integrated μ f)
  apply ContinuousLinearMap.ext
  intro x
  have hi : Integrable (fun g => f g • ρ g x) μ :=
    (f.continuous.smul (q.continuous x)).integrable_of_hasCompactSupport
      f.hasCompactSupport.smul_right
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, integrated_apply,
    integrated_apply, ← (R r).integral_comp_comm hi]
  simp only [map_smul, B.commutes]

private theorem restrict_integrated (a : Label Z χ) (x : constituent R a) :
    q.integrated μ f x = ((q.model a).integrated μ f x).val := by
  rw [integrated_apply]
  refine Eq.trans ?_ (congrArg Subtype.val ((q.model a).integrated_apply μ f x).symm)
  exact (q.model a).P.space.subtypeₗᵢ.integral_comp_comm (μ := μ)
    (fun g => f g • (q.model a).act g x)

private theorem integrated_expansion (B : IntertwiningBasis Z χ ρ R) :
    (IsTraceClass (q.integrated μ f) ↔ ∀ a, (q.classes a).Traceable μ f) ∧
    (IsTraceClass (q.integrated μ f) → ∀ r : E,
      IsTraceClass ((R r).comp (q.integrated μ f)) ∧
      operatorTrace ((R r).comp (q.integrated μ f)) =
        Finsupp.lift ℂ ℂ _ (fun p => p.character μ f) (virtual q.classes r)) := by
  obtain ⟨d, hi, _, _, hc⟩ := resolution E Z χ B.central H R B.inverse
  obtain ⟨T, hT, _⟩ := (hc _).mp (integrated_commute q μ f B)
  have ht (a : Label Z χ) : T a = (q.model a).integrated μ f := by
    have he := hT a (firstCopy a)
    rw [hi] at he
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact (congrArg (fun F => F x) he.symm).trans (restrict_integrated q μ f a x)
  obtain ⟨hiff, htr⟩ := trace_expansion E Z χ _ id H (fun a => ↥(constituent R a))
    R d (q.integrated μ f) T hT
  constructor
  · rw [hiff]
    exact forall_congr' fun a => by
      rw [ht]
      exact (UnitaryClass.ofModel_traceable_iff (q.model a) μ f).symm
  · intro h r
    obtain ⟨htc, he⟩ := htr h r
    refine ⟨htc, he.trans ?_⟩
    simp only [virtual, map_sum, Finsupp.lift_apply, Finsupp.sum_single_index,
      zero_smul, id_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hta := hiff.mp h a
    rw [ht] at hta
    rw [ht, Packet.classes, (UnitaryClass.character_ofModel (q.model a) μ f hta).2]
    rfl

private theorem integrated_descend [IsTopologicalGroup G] (C : Subgroup G) (ζ : C →* Circle)
    (hC : C ≤ Subgroup.center G) (hζ : ∀ z : C, ∀ x, ρ z.val x = (ζ z : ℂ) • x)
    (μC : Measure C) [Measure.IsMulRightInvariant μC]
    [MeasurableSpace (LeftQuotient C)] (ν : Measure (LeftQuotient C))
    (hν : IsCompatible C μ μC ν) (f' : C_c(G, ℂ))
    (he : CentralLift.project μC ζ f = CentralLift.project μC ζ f') :
    q.integrated μ f = q.integrated μ f' := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  let v : (⊤ : Submodule ℂ H) := ⟨x, Submodule.mem_top⟩
  have hi := CentralLift.inner_integrated μC ζ μ q.continuous (⊤ : Submodule ℂ H) hC
    (fun z w _ => hζ z w) hν
  rw [integrated_apply, integrated_apply]
  change inner ℂ y (∫ g, f g • ρ g v.val ∂μ) = inner ℂ y (∫ g, f' g • ρ g v.val ∂μ)
  rw [(hi f v y).2, (hi f' v y).2, he]

theorem integrated : IntegratedStatement.{u, v, w} := by
  intro E _ _ Z χ G _ _ _ _ _ _ H _ _ _ ρ R B q μ _ f
  obtain ⟨h, ht⟩ := integrated_expansion q μ f B
  exact ⟨h, ht, integrated_descend q μ f⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
