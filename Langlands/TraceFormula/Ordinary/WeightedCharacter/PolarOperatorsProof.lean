import Langlands.TraceFormula.Ordinary.WeightedCharacter.PolarOperators
import Langlands.TraceFormula.Ordinary.WeightedCharacter.PolarFactorsProof

/-! # Isometries and analytic columns from the common pole clearing -/

noncomputable section
open Filter Langlands.Plancherel
open scoped Topology NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open UnramifiedOperatorFamily
universe u u' v w

namespace PolarOperators

variable {G : Type u} [Group G] [TopologicalSpace G] {κ : Type u'} {ν : κ → (G →* ℝ≥0ˣ)}
  {χ : ℂ → unramifiedCharacters ν}
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem analytic_regular
    (ha : ∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation ν g (χ z)) Set.univ)
    (b : unramifiedRegularFunctions ν) (x : ℂ) :
    AnalyticAt ℂ (fun z => b.val (χ z)) x := by
  refine Algebra.adjoin_induction
    (p := fun a _ => AnalyticAt ℂ (fun z => a (χ z)) x) ?_ ?_ ?_ ?_ b.property
  · rintro _ ⟨g, rfl⟩
    exact ha g x (Set.mem_univ _)
  · intro c
    exact analyticAt_const
  · intro _ _ _ _ h h'
    exact h.add h'
  · intro _ _ _ _ h h'
    exact h.mul h'

private theorem axis_analytic (t : ℝ) : AnalyticAt ℝ axis t :=
  (Complex.ofRealCLM.analyticAt t).mul analyticAt_const

private theorem isolated
    (ha : ∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation ν g (χ z)) Set.univ)
    (q : unramifiedRegularFunctions ν) {y : ℝ} (hy : q.val (χ (axis y)) ≠ 0) (t : ℝ) :
    ∀ᶠ x in 𝓝[≠] t, q.val (χ (axis x)) ≠ 0 := by
  have hc : AnalyticOnNhd ℝ (fun x => q.val (χ (axis x))) Set.univ :=
    fun x _ => (analytic_regular ha q (axis x)).restrictScalars.comp (axis_analytic x)
  refine ((hc t (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
  intro he
  exact hy (hc.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_univ
      (Set.mem_univ t) he (Set.mem_univ y))

private theorem normalized
    (ha : ∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation ν g (χ z)) Set.univ)
    {q : unramifiedRegularFunctions ν} {D : Set ℝ} {J : D → V →ₗ[ℂ] W}
    (hc : ClearedLine χ q J) {u : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u (Set.range axis)) :
    ∃ B : ℝ → V →ₗ[ℂ] W,
      (∀ t : D, B t = (polarFactor (fun z => q.val (χ z)) u (axis t))⁻¹ • J t) ∧
      ∀ z, AnalyticOnNhd ℝ (fun t => B t z) Set.univ := by
  obtain ⟨b, N, hb, hN, he⟩ := hc
  refine ⟨fun t => u (axis t) • (b.val (χ (axis t)))⁻¹ • N (χ (axis t)), ?_, ?_⟩
  · intro t
    dsimp only
    rw [he, inv_smul_smul₀ (hb t), polarFactor, inv_inv, smul_smul, mul_comm]
  · intro z t _
    obtain ⟨n, c, w, hw⟩ := hN z
    have hc : AnalyticAt ℂ (fun x => N (χ x) z) (axis t) := by
      have hs : AnalyticAt ℂ (fun x => ∑ k, (c k).val (χ x) • w k) (axis t) :=
        Finset.analyticAt_fun_sum _ fun k _ =>
          (analytic_regular ha (c k) (axis t)).fun_smul analyticAt_const
      exact hs.congr (Eventually.of_forall fun x => (hw ⟨χ x, Set.mem_univ _⟩).symm)
    exact ((hu _ ⟨t,rfl⟩).fun_smul
      (((analytic_regular ha b (axis t)).inv (hb t)).fun_smul hc)).restrictScalars.comp
        (axis_analytic t)

private theorem assemble {D : Set ℝ} (hD : Dense D)
    (B : ℝ → V →ₗ[ℂ] W) (C : ℝ → W →ₗ[ℂ] V)
    (hb : ∀ z, AnalyticOnNhd ℝ (fun t => B t z) Set.univ)
    (hc : ∀ z, AnalyticOnNhd ℝ (fun t => C t z) Set.univ)
    (hn : ∀ t : D, ∀ z, ‖B t z‖ = ‖z‖)
    (hr : ∀ t : D, ∀ z, B t (C t z) = z) :
    ∃ U : ℝ → V ≃ₗᵢ[ℂ] W, (∀ t, (U t).toLinearIsometry.toLinearMap = B t) ∧
      ∀ t, (U t).symm.toLinearIsometry.toLinearMap = C t := by
  have hB : ∀ z, Continuous fun t => B t z :=
    fun z => continuous_iff_continuousAt.mpr fun x => (hb z x (Set.mem_univ _)).continuousAt
  have hC : ∀ z, Continuous fun t => C t z :=
    fun z => continuous_iff_continuousAt.mpr fun x => (hc z x (Set.mem_univ _)).continuousAt
  have hnorm : ∀ t z, ‖B t z‖ = ‖z‖ := fun t z =>
    congrFun (Continuous.ext_on hD (hB z).norm (continuous_const (y := ‖z‖))
      fun y hy => hn ⟨y,hy⟩ z) t
  let T := fun t => (⟨B t, hnorm t⟩ : V →ₗᵢ[ℂ] W)
  have he : ∀ t z, T t (C t z) = z := by
    intro t z
    have ht : Continuous fun y => T y (C y z) := by
      have hT : ∀ v, Continuous fun y => T y v := hB
      refine continuous_iff_continuousAt.mpr fun x => ((hT (C x z)).tendsto x).congr_dist ?_
      simpa only [LinearIsometry.dist_map, dist_comm] using
        tendsto_iff_dist_tendsto_zero.mp ((hC z).tendsto x)
    exact congrFun (Continuous.ext_on hD ht (continuous_const (y := z))
      fun y hy => hr ⟨y,hy⟩ z) t
  let U := fun t => LinearIsometryEquiv.ofSurjective (T t) (fun z => ⟨C t z, he t z⟩)
  refine ⟨U, fun _ => rfl, ?_⟩
  intro t
  exact LinearMap.ext fun z => (U t).symm_apply_eq.mpr (he t z).symm

end PolarOperators

open PolarOperators

theorem polarOperators : PolarOperatorsStatement.{u,u',v,w} := by
  intro G _ _ κ ν χ ha q n d hdiv hd hbound hp V _ _ W _ _ D hD hn J J' hJ hJ' hnorm hcomp
  obtain ⟨m, hm⟩ := hdiv
  let Q := fun z => q.val (χ z)
  let σ := lineFraction χ m d
  let μ := lineFraction χ n d
  have he : ∀ z, μ z = Q z ^ 2 * σ z := by
    intro z
    dsimp only [μ, Q, σ, lineFraction]
    rw [hm, ← mul_div_assoc]
    rfl
  have hQ : ∀ t, μ (axis t) ≠ 0 → Q (axis t) ≠ 0 := by
    intro t h ht
    rw [he, ht] at h
    simp at h
  have hσ : AnalyticOnNhd ℂ σ (Set.range axis) := by
    rintro _ ⟨t, rfl⟩
    exact (analytic_regular ha m _).div (analytic_regular ha d _) (hd t)
  obtain ⟨y, hy⟩ := hD.nonempty
  have hq := isolated ha q (y := y)
    (hQ y (div_ne_zero (hn ⟨y,hy⟩) (hd y)))
  have hb : ∃ C : ℝ, ∀ t, ‖Q (axis t)‖ ^ 2 ≤ C * ‖μ (axis t)‖ := by
    obtain ⟨C, hC⟩ := hbound
    refine ⟨C, fun t => ?_⟩
    dsimp only [μ, lineFraction]
    rw [norm_div, ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr (hd t))]
    exact hC t
  obtain ⟨u, v, hu, hv, huv, hop, hμ, hreg⟩ := polarFactors Q σ μ
    (fun z _ => analytic_regular ha q z) hσ (fun _ => Eventually.of_forall he) hq hp hb
  obtain ⟨B, heB, hB⟩ := normalized ha hJ hu
  obtain ⟨C, heC, hC⟩ := normalized ha hJ' hv
  have hnB : ∀ t : D, ∀ z, ‖B t z‖ = ‖z‖ := by
    intro t z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h₁ : ‖Q (axis t) * u (axis t)‖ ^ 2 = ‖μ (axis t)‖ := by
      rw [norm_mul, mul_pow, (huv t).2.2.1, he, norm_mul, norm_pow]
    rw [heB, polarFactor, inv_inv, LinearMap.smul_apply, norm_smul, mul_pow]
    exact (congrArg (· * ‖J t z‖ ^ 2) h₁).trans (hnorm t z)
  have hr : ∀ t : D, ∀ z, B t (C t z) = z := by
    intro t z
    rw [heB, heC, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
      ← mul_inv, ← (hμ t).self_of_nhds]
    exact hcomp t z
  obtain ⟨U, hU, hU'⟩ := assemble hD B C hB hC hnB hr
  refine ⟨polarFactor Q u, polarFactor Q v, U, hop, fun t h => hreg t (hQ t h), ?_, ?_, ?_⟩
  · exact fun t => ⟨(hU t).trans (heB t), (hU' t).trans (heC t)⟩
  · intro z
    change AnalyticOnNhd ℝ (fun t => (U t).toLinearIsometry.toLinearMap z) Set.univ
    simp only [hU]
    exact hB z
  · intro z
    change AnalyticOnNhd ℝ (fun t => (U t).symm.toLinearIsometry.toLinearMap z) Set.univ
    simp only [hU']
    exact hC z

end Langlands.TraceFormula.Ordinary.WeightedCharacter
