import Langlands.TraceFormula.Ordinary.WeightedCharacter.OperatorNormalization
import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeightProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambersProof

/-! # Comparing the norm limits by testing against continuous linear functionals -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Analysis.OperatorIdeals
open scoped Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w

open TraceChambers BanachWeight

namespace OperatorNormalization

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R A : Finset E} {a : Submodule ℝ E} {r s : E → ℂ → ℂ}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    {N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S} {x : StrongDual ℝ a}
    {P Q : H →L[ℂ] H}

private theorem separate {U V : H →L[ℂ] H}
    (h : ∀ L : StrongDual ℂ (H →L[ℂ] H), L U = L V) : U = V := by
  obtain ⟨L, -, hL⟩ := exists_dual_vector'' ℂ (U - V)
  rw [map_sub, h L, sub_self] at hL
  exact sub_eq_zero.mp (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hL.symm))

private theorem one_analytic (R : Finset E) (a : Submodule ℝ E) :
    AnalyticChambers R a (fun _ _ _ => 1) := by
  intro y
  exact ⟨IsFamilyGerm.of_analytic (fun _ _ => analyticAt_const)
    (Eventually.of_forall fun _ _ _ _ _ _ _ _ => rfl), fun _ _ => analyticAt_const⟩

private theorem line {f : ℂ → ℂ} {u : ℝ} (hf : AnalyticAt ℂ f (axis u)) :
    AnalyticAt ℝ (fun t : ℝ => f (axis (u + t))) 0 := by
  have ha : AnalyticAt ℝ (fun t : ℝ => u + t) 0 := analyticAt_const.add analyticAt_id
  have hb : AnalyticAt ℝ f (axis (u + 0)) := by simpa only [add_zero] using hf.restrictScalars
  exact hb.comp (f := fun t : ℝ => axis (u + t)) ((analyticAt_axis _).comp ha)

private theorem regular_germ (hR : IsRootSet R) (ha : IsLeviSpace R a) (hA : A ⊆ R)
    (hx : x ∈ regularAxis a A r s) :
    IsFamilyGerm R a (regularMuFamily a A r s (fun _ _ _ => 1) x) := by
  let f := onRootLine a r x
  let g := onRootLine a s x
  let μ := fun α t => (f α t * g α t)⁻¹
  have hf (α : E) (hα : α ∈ A) : RegularFactors (f α) (g α) (μ α) := by
    obtain ⟨hr, hs, hr0, hs0⟩ := hx α hα
    exact ⟨line hr, line hs, by simpa only [f, onRootLine, add_zero] using hr0,
      by simpa only [g, onRootLine, add_zero] using hs0, Eventually.of_forall fun _ => rfl⟩
  have hc := ((one_analytic R a x).1).correct_analytic hA (fun α => relShift (f α))
    (fun α hα => ⟨analyticAt_const.mul (hf α hα).1, inv_mul_cancel₀ (hf α hα).2.2.1⟩)
  exact (regularNormalization R a hR ha A hA f g μ hf _ hc).2.1

private theorem smooth_mul {D : Finset E → StrongDual ℝ a → H →L[ℂ] H}
    (hd : SmoothGerm R a D) {c : Finset E → StrongDual ℝ a → ℂ} (hc : IsFamilyGerm R a c) :
    SmoothGerm R a (fun S Λ => c S Λ • D S Λ) := by
  obtain ⟨b, hb, he⟩ := hc
  filter_upwards [hd, he.eventually_nhds] with Λ hΛ heΛ
  constructor
  · intro S hS
    have hs : ContDiffAt ℝ ∞ (c S) Λ := (hb.1 S hS).contDiffAt.congr_of_eventuallyEq
      (heΛ.mono fun _ h => h S hS)
    exact hs.smul (hΛ.1 S hS)
  · intro S hS T hT v hv h
    rw [heΛ.self_of_nhds S hS, heΛ.self_of_nhds T hT, hb.2 S hS T hT v hv Λ h,
      hΛ.2 S hS T hT v hv h]

private theorem smooth_block [CompleteSpace H] (hN : RankOneTransitions R a N)
    (hb : ∀ S ∈ parabolics R a, AnalyticAt ℝ (block a N x P Q S) 0) :
    SmoothGerm R a (block a N x P Q) := by
  have he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
      AnalyticAt ℝ (block a N x P Q S) Λ :=
    (eventually_all_finset _).mpr fun S hS => (hb S hS).eventually_analyticAt
  filter_upwards [he] with Λ hΛ
  refine ⟨fun S hS => (hΛ S hS).contDiffAt, fun S hS T hT v hv h => ?_⟩
  rw [block, block, hN.wall x hS hT hv h]

/-- For scalar continuation the block at `x` may be held fixed as the base point varies. -/
private def probe (a : Submodule ℝ E) (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S)
    (x : StrongDual ℝ a) (P Q : H →L[ℂ] H) (L : StrongDual ℂ (H →L[ℂ] H))
    (_ : StrongDual ℝ a) (S : Finset E) (Λ : StrongDual ℝ a) := L (block a N x P Q S Λ)

private theorem analytic_probe (hN : RankOneTransitions R a N)
    (hb : ∀ S ∈ parabolics R a, AnalyticAt ℝ (block a N x P Q S) 0)
    (L : StrongDual ℂ (H →L[ℂ] H)) : AnalyticChambers R a (probe a N x P Q L) := by
  have hs (S : Finset E) (hS : S ∈ parabolics R a) :
      AnalyticAt ℝ (fun Λ => L (block a N x P Q S Λ)) 0 :=
    ((L.restrictScalars ℝ).analyticAt _).comp (hb S hS)
  intro y
  refine ⟨IsFamilyGerm.of_analytic hs ?_, fun S hS => ?_⟩
  · refine Eventually.of_forall fun Λ S hS T hT v hv h => ?_
    change L (block a N x P Q S Λ) = L (block a N x P Q T Λ)
    rw [block, block, hN.wall x hS hT hv h]
  · have hy : AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a => p.2) (y, 0) :=
      analyticAt_snd
    exact (hs S hS).comp_of_eq hy rfl

variable [CompleteSpace H]

private theorem limit_spec (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {D : Finset E → StrongDual ℝ a → H →L[ℂ] H} (hd : SmoothGerm R a D) :
    Tendsto (weightedSum R a D) (𝓝[regular R a] 0) (𝓝 (limitOp R a D)) ∧
    ∀ L : StrongDual ℂ (H →L[ℂ] H), HasWeight R a (fun S Λ => L (D S Λ)) (L (limitOp R a D)) := by
  have : NeBot (𝓝[regular R a] 0) := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  obtain ⟨f, -, -, ht, hL⟩ := banachWeight R a hR ha D hd
  rw [limitOp, ht.limUnder_eq]
  exact ⟨ht, hL⟩

private theorem value (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : Finset E → StrongDual ℝ a → ℂ} {z : ℂ} (hz : HasWeight R a c z) :
    z = weight R a c := by
  have : NeBot (𝓝[regular R a] 0) := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  exact (Tendsto.limUnder_eq (f := 𝓝[regular R a] 0) (g := cM R a c) hz).symm

omit [CompleteSpace H] in
private theorem projected_canonical (A : Finset E) (r s : E → ℂ → ℂ)
    (L : StrongDual ℂ (H →L[ℂ] H)) :
    (fun S Λ => L (canonicalBlock a A r s N x P Q S Λ)) =
      canonicalFamily a A r s (probe a N x P Q L) x := by
  funext S Λ
  simp only [canonicalBlock, canonicalFamily, correct, mul_one, map_smul, smul_eq_mul, probe]

omit [CompleteSpace H] in
private theorem projected_regular (A : Finset E) (r s : E → ℂ → ℂ)
    (L : StrongDual ℂ (H →L[ℂ] H)) :
    (fun S Λ => L (regularBlock a A r s N x P Q S Λ)) =
      regularMuFamily a A r s (probe a N x P Q L) x := by
  funext S Λ
  simp only [regularBlock, regularMuFamily, muNormalize, correct, mul_one, map_smul, smul_eq_mul,
    probe, mul_assoc]

omit [FiniteDimensional ℝ E] in
private theorem pairing (B : H →L[ℂ] H) (hB : IsTraceClass B) :
    probe a N x P Q (tracePair B hB) x = traced a N (fun _ => (P.comp B).comp Q) x := by
  funext S Λ
  rw [probe, tracePair_eq, traced]
  exact (operatorTraceCyclicity H H B ((shift a N x S Λ).comp P) Q hB).2.2.symm

end OperatorNormalization

open OperatorNormalization

theorem operatorNormalization : OperatorNormalizationStatement.{u,v,w} := by
  intro E _ _ _ R a hR ha A hA hn r s hp H _ _ _ K _ _ N hN x P Q hb
  let D := block a N x P Q
  let Dμ := canonicalBlock a A r s N x P Q
  have hd : SmoothGerm R a D := smooth_block hN hb
  have hdμ : SmoothGerm R a Dμ := smooth_mul hd (((one_analytic R a).canonical hA hp x).1)
  obtain ⟨ht, he⟩ := limit_spec hR ha hd
  obtain ⟨htμ, heμ⟩ := limit_spec hR ha hdμ
  have hproj (L : StrongDual ℂ (H →L[ℂ] H)) :
      HasWeight R a (canonicalFamily a A r s (probe a N x P Q L) x) (L (limitOp R a Dμ)) := by
    have h := heμ L
    rw [projected_canonical] at h
    exact h
  refine ⟨ht, htμ, ?_, ?_, ?_⟩
  · intro hx
    have hr : SmoothGerm R a (regularBlock a A r s N x P Q) :=
      smooth_mul hd (regular_germ hR ha hA hx)
    obtain ⟨htr, her⟩ := limit_spec hR ha hr
    have eq : limitOp R a (regularBlock a A r s N x P Q) = limitOp R a Dμ := by
      apply separate
      intro L
      have h := her L
      rw [projected_regular] at h
      obtain ⟨-, -, hc, -, hu, -⟩ := axisContinuation R a hR ha A hA hn r s hp _
        (analytic_probe hN hb L)
      exact (h.unique (hu x hx) hR ha).trans ((hproj L).unique (hc x) hR ha).symm
    rw [eq] at htr
    exact htr
  · intro hz
    constructor
    · apply separate
      intro L
      have h : HasWeight R a (probe a N x P Q L x) (L (limitOp R a D)) := he L
      rw [value hR ha h, LeviWeights.central hR ha ((analytic_probe hN hb L x).1) hz]
      rw [probe, block, shift_zero, ContinuousLinearMap.id_comp]
    · apply separate
      intro L
      have hg := ((analytic_probe hN hb L).canonical hA hp x).1
      rw [value hR ha (hproj L), LeviWeights.central hR ha hg hz]
      simp [canonicalFamily, correct, probe, block, shift_zero]
  · intro B hB
    refine ⟨isTraceClass_sandwich B P Q hB, isTraceClass_postcomp _ _ hB,
      isTraceClass_postcomp _ _ hB, ?_, ?_⟩
    · have h : HasWeight R a (probe a N x P Q (tracePair B hB) x)
          (operatorTrace ((limitOp R a D).comp B)) := he (tracePair B hB)
      rw [pairing B hB] at h
      exact value hR ha h
    · have h := value hR ha (hproj (tracePair B hB))
      unfold canonicalFamily at h
      rw [pairing B hB] at h
      exact h

end Langlands.TraceFormula.Ordinary.WeightedCharacter
