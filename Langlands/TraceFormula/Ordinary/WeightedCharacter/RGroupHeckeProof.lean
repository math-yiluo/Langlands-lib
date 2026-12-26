import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupHecke
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupIntegratedProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralLiftDensityProof
import Langlands.Analysis.CompactCharacterTrace

/-! # Compact open fixed spaces for integrated operators on central lifts -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

universe u v w

section Translation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

private def leftShift (k : G) (F : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun g := F (k⁻¹ * g)
  continuous_toFun := F.continuous.comp (continuous_const.mul continuous_id)
  hasCompactSupport' := F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft k⁻¹)

omit [BorelSpace G] in
private theorem project_leftShift (C : Subgroup G) (hC : C ≤ Subgroup.center G)
    (μC : Measure C) (ζ : C →* Circle) (k : G) (F : C_c(G, ℂ)) (g : G) :
    CentralLift.project μC ζ (leftShift k F) g = CentralLift.project μC ζ F (k⁻¹ * g) := by
  unfold CentralLift.project
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  change F (k⁻¹ * (c.val * g)) * _ = _
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (hC c.property) k⁻¹, mul_assoc]

private theorem integrated_leftShift [SecondCountableTopology G]
    {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)}
    (q : Packet Z χ ρ R) (μ : Measure G) [IsHaarMeasure μ]
    (k : G) (F : C_c(G, ℂ)) (x : H) :
    q.integrated μ (leftShift k F) x = ρ k (q.integrated μ F x) := by
  let U : H →ₗᵢ[ℂ] H := ⟨ρ k, q.isometry k⟩
  simp only [Packet.integrated, TwistedDiscrete.integratedOperator_apply]
  refine Eq.trans ?_ (U.integral_comp_comm (μ := μ) (fun g => F g • ρ g x))
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => leftShift k F g • ρ g x) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change F (k⁻¹ * (k * g)) • ρ (k * g) x = ρ k (F g • ρ g x)
  rw [inv_mul_cancel_left, map_mul, Module.End.mul_apply, map_smul]

end Translation

theorem hecke : HeckeStatement.{u,v,w} := by
  intro E _ _ Z χ G _ _ _ _ _ _ _ _ _ H _ _ _ ρ R B hadm q C _ ω hC hc hω
    μ _ μC _ _ _ _ ν hν f
  refine ⟨(centralLiftDensity C hc μC).1 ω.toMonoidHom f f.locallyConstant.continuous
    f.isEquivariant (CentralCharacterTestSupport.hasCompactSupportModulo f), ?_⟩
  obtain ⟨K, hK⟩ := CentralCharacterTest.exists_isBiInvariant hC
    (f : Hecke.CentralCharacterTest C ω)
  refine ⟨K, fun F hF => ?_⟩
  have ht := integrated E Z χ G H ρ R B q μ F
  have hfix (x : H) : q.integrated μ F x ∈ fixedVectors ρ K.toSubgroup := by
    intro k
    change ρ k.val (q.integrated μ F x) = q.integrated μ F x
    rw [← integrated_leftShift]
    have he : CentralLift.project μC ω.toMonoidHom F =
        CentralLift.project μC ω.toMonoidHom (leftShift k.val F) := by
      funext g
      rw [project_leftShift C hC, hF]
      have hh := hK _ (K.toSubgroup.inv_mem k.property) _ K.toSubgroup.one_mem g
      rw [mul_one] at hh
      exact hh.symm
    rw [ht.2.2 C ω.toMonoidHom hC hω μC ν hν _ he]
  have := hadm K
  have htc := Analysis.isTraceClass_of_range_le (fixedVectors ρ K.toSubgroup)
    (q.integrated μ F) hfix
  exact ⟨hfix, htc, ht.1.mp htc, ht.2.1 htc⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
