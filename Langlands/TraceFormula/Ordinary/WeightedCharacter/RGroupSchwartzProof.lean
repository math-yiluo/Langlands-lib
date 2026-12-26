import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartz
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupIntegratedProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralCoefficientProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralSchwartzExtensionProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CentralLiftDensityProof
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # Extension of the twisted trace by finite-dimensional compression -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported InnerProductSpace Pointwise

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open HarishChandraSchwartz (CompactOpenSubgroup)
open CentralSchwartz (Level ofLevel)

universe u v w

private theorem trace_on_range {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ S) (A : H →L[ℂ] H)
    (hA : ∀ x, A x ∈ S) :
    IsTraceClass A ∧ operatorTrace A = ∑ i, ⟪(b i : H), A (b i)⟫_ℂ := by
  have : CompleteSpace S := FiniteDimensional.complete ℂ S
  let p := A.codRestrict S hA
  obtain ⟨h, he⟩ := operatorTrace_finite_compression S.subtypeL p
  rw [operatorTrace_eq_sum_diagonal b] at he
  exact ⟨h, he⟩

section LevelTrace

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Representation ℂ G H} {R : E →* (H →L[ℂ] H)}
  (B : IntertwiningBasis Z χ ρ R) (q : Packet Z χ ρ R)
  {C : Subgroup G} {ζ : C →* Circle} {Ξ σ : G → ℝ}
  {μ : Measure G} [IsHaarMeasure μ] {μC : Measure C} [IsMulRightInvariant μC]
  [MeasurableSpace (LeftQuotient C)] {ν : Measure (LeftQuotient C)}
  (D : SchwartzData ρ C ζ Ξ σ μ μC ν) (r : E) (K : CompactOpenSubgroup G)

include B in
omit [Fintype E] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [CompleteSpace H] in
private theorem preserves_fixed (x : H) (hx : x ∈ fixedVectors ρ K.toSubgroup) :
    R r x ∈ fixedVectors ρ K.toSubgroup := by
  intro k
  change ρ k.val (R r x) = R r x
  rw [← B.commutes]
  exact congrArg (R r) (hx k)

include B D in
private theorem fixed_range (f : Level Ξ σ C ζ K) (F : C_c(G, ℂ))
    (hF : CentralLift.project μC ζ F = (f : G → ℂ)) (x : H) :
    ((R r).comp (q.integrated μ F)) x ∈ fixedVectors ρ K.toSubgroup := by
  apply preserves_fixed B r K
  intro k
  let k' := k.val
  let F' : C_c(G, ℂ) :=
    { toFun := fun g => F (k'⁻¹ * g)
      continuous_toFun := F.continuous.comp (continuous_const.mul continuous_id)
      hasCompactSupport' := F.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft k'⁻¹) }
  have hp : CentralLift.project μC ζ F = CentralLift.project μC ζ F' := by
    funext g
    calc
      _ = CentralLift.project μC ζ F (k'⁻¹ * g) := by
        rw [hF]
        simpa using (f.isBiInvariant _ (K.toSubgroup.inv_mem k.property) _
          K.toSubgroup.one_mem g).symm
      _ = _ := by
        unfold CentralLift.project
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change F (z.val * (k'⁻¹ * g)) * _ = F (k'⁻¹ * (z.val * g)) * _
        rw [← mul_assoc, ← Subgroup.mem_center_iff.mp (D.central z.property) k'⁻¹, mul_assoc]
  have he := (integrated E Z χ G H ρ R B q μ F).2.2 C ζ D.central D.scalar μC ν D.compatible F' hp
  change ρ k' (q.integrated μ F x) = q.integrated μ F x
  refine Eq.trans ?_ (congrArg (fun A : H →L[ℂ] H => A x) he.symm)
  let U : H →ₗᵢ[ℂ] H := ⟨ρ k', q.isometry k'⟩
  simp only [Packet.integrated, TwistedDiscrete.integratedOperator_apply]
  refine Eq.trans (U.integral_comp_comm (μ := μ) (fun g => F g • ρ g x)).symm ?_
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => F' g • ρ g x) k']
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change ρ k' (F g • ρ g x) = F (k'⁻¹ * (k' * g)) • ρ (k' * g) x
  rw [inv_mul_cancel_left, map_mul, Module.End.mul_apply, map_smul]

variable [BorelSpace (LeftQuotient C)]

include B D in
private theorem diagonal_entry (x : fixedVectors ρ K.toSubgroup) :
    ∃ L : CentralSchwartz Ξ σ C ζ →L[ℂ] ℂ,
      ∀ (f : CentralSchwartz Ξ σ C ζ) (F : C_c(G, ℂ)),
        CentralLift.project μC ζ F = (f : G → ℂ) →
        L f = ⟪(x : H), ((R r).comp (q.integrated μ F)) (x : H)⟫_ℂ := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨K⟩
  let y : fixedVectors ρ K.toSubgroup := ⟨R r x, preserves_fixed B r K _ x.property⟩
  let a (g : G) := ⟪(x : H), ρ g (y : H)⟫_ℂ
  have ha : Continuous a := continuous_const.inner (q.continuous y)
  have he (z : C) (g : G) : a (z.val * g) = (ζ z : ℂ) * a g := by
    unfold a
    rw [map_mul, Module.End.mul_apply, D.scalar, inner_smul_right]
  obtain ⟨M, hM, hb⟩ := D.bound K x y
  obtain ⟨s, hs⟩ := D.integrable
  obtain ⟨L, hL⟩ := centralCoefficient C ζ Ξ σ D.positive D.nonneg ν s hs a M ha he hM hb
  refine ⟨L, fun f F hF => ?_⟩
  rw [(hL f).2.2.2 μ μC D.compatible F hF]
  have hi : Integrable (fun g => F g • ρ g (x : H)) μ :=
    (F.continuous.smul (q.continuous x)).integrable_of_hasCompactSupport
      F.hasCompactSupport.smul_right
  rw [ContinuousLinearMap.comp_apply, Packet.integrated, TwistedDiscrete.integratedOperator_apply,
    ← (R r).integral_comp_comm hi, ← integral_inner ((R r).integrable_comp hi)]
  simp only [a, y, map_smul, B.commutes, inner_smul_right]

include B D in
private theorem level_trace :
    ∃ L : Level Ξ σ C ζ K →L[ℂ] ℂ,
      ∀ (f : Level Ξ σ C ζ K) (F : C_c(G, ℂ)),
        CentralLift.project μC ζ F = (f : G → ℂ) →
        IsTraceClass ((R r).comp (q.integrated μ F)) ∧
        L f = operatorTrace ((R r).comp (q.integrated μ F)) := by
  classical
  have := D.finite K
  let S := fixedVectors ρ K.toSubgroup
  let b := stdOrthonormalBasis ℂ S
  choose L hL using fun i => diagonal_entry B q D r K (b i)
  let j : Level Ξ σ C ζ K →L[ℂ] CentralSchwartz Ξ σ C ζ :=
    ⟨ofLevel K, CentralSchwartz.continuous_ofLevel K⟩
  refine ⟨(∑ i, L i).comp j, fun f F hF => ?_⟩
  obtain ⟨ht, he⟩ := trace_on_range S b _ (fixed_range B q D r K f F hF)
  refine ⟨ht, ?_⟩
  rw [he, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hL i (j f) F hF

end LevelTrace

private theorem projected_support {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {C : Subgroup G} {ζ : C →* Circle} {μC : Measure C}
    {f : G → ℂ} (hf : IsLocallyConstant f) {F : C_c(G, ℂ)}
    (hF : CentralLift.project μC ζ F = f) : HasCompactSupportModulo C f := by
  have hcl : IsClosed (Function.support f) := (hf.isClopen_fiber 0).compl.isClosed
  refine ⟨tsupport F, F.hasCompactSupport, ?_⟩
  rw [tsupport, hcl.closure_eq]
  intro g hg
  by_contra h
  have hz (z : C) : F (z.val * g) = 0 := by
    by_contra hn
    exact h ⟨z.val⁻¹, C.inv_mem z.property, z.val * g, subset_closure hn, inv_mul_cancel_left _ _⟩
  apply hg
  rw [← hF]
  simp [CentralLift.project, hz]

theorem schwartz : SchwartzStatement.{u,v,w} := by
  classical
  intro E _ _ Z χ G _ _ _ _ _ _ _ _ H _ _ _ ρ R B q C ζ Ξ σ μ _ μC _ _ _ _ _ ν D r
  obtain ⟨K₀, hK₀⟩ := D.level
  have : Nonempty (CompactOpenSubgroup G) := ⟨K₀⟩
  let lift (f : G → ℂ) := Classical.epsilon (fun F : C_c(G, ℂ) => CentralLift.project μC ζ F = f)
  let T (f : G → ℂ) := operatorTrace ((R r).comp (q.integrated μ (lift f)))
  have hl (f : G → ℂ) (hc : Continuous f) (he : IsEquivariant C ζ f)
      (hs : HasCompactSupportModulo C f) : CentralLift.project μC ζ (lift f) = f :=
    Classical.epsilon_spec ((centralLiftDensity C D.closed μC).1 ζ f hc he hs)
  have ht (K : CompactOpenSubgroup G) : ∃ A : Level Ξ σ C ζ K →L[ℂ] ℂ,
      ∀ f : Level Ξ σ C ζ K, HasCompactSupportModulo C f → A f = T f := by
    obtain ⟨A, ha⟩ := level_trace B q D r K
    exact ⟨A, fun f hs =>
      (ha f _ (hl f f.isBiInvariant.isLocallyConstant.continuous f.isEquivariant hs)).2⟩
  obtain ⟨L, hL, hu⟩ := centralSchwartzExtension C ζ Ξ σ D.positive D.continuous
    D.invariant K₀ hK₀ D.sublevels T ht
  refine ⟨L, ?_, ?_⟩
  · intro f F hF
    obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
    let x : Level Ξ σ C ζ K := (⟨_, hK⟩ : CentralSchwartz.levelSubmodule Ξ σ C ζ K.toSubgroup)
    have hs := projected_support hK.1.1.isLocallyConstant hF
    have he := hl f hK.1.1.isLocallyConstant.continuous f.isEquivariant hs
    obtain ⟨A, ha⟩ := level_trace B q D r K
    exact ⟨(ha x F hF).1, (hL f hs).trans ((ha x _ he).2.symm.trans (ha x F hF).2)⟩
  · intro A ha
    apply hu
    intro f hs
    obtain ⟨_, hK⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
    exact (ha f _ (hl f hK.1.1.isLocallyConstant.continuous f.isEquivariant hs)).2

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
