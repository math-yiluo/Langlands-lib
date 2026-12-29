import Langlands.Geometry.Manifold.BoundarylessExponential
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # Smoothness of continuous one-parameter subgroups

In exponential coordinates the logarithms at successive dyadic times halve.
Continuity then identifies the entire subgroup with a rescaled smooth flow.
-/

noncomputable section
open Filter Function Set Langlands.Geometry.Manifold
open scoped ContDiff Manifold Topology

namespace Langlands.TraceFormula.Local.ConstantTerm.Flow

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [LieGroup I ∞ G]
  [CompleteSpace E]

omit [I.Boundaryless] [CompleteSpace E] [T2Space G] in
private theorem contMDiff_leftInvariantField_one (p : E) :
    ContMDiff I I.tangent 1
      (fun z : G => (⟨z, mulInvariantVectorField (I := I) (G := G) p z⟩ : TangentBundle I G)) := by
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  exact (contMDiff_mulInvariantVectorField p).of_le (by simp)

/-- Evaluating the exponential at `s • v` gives the time `s` value of the flow of `v`. -/
theorem exp_smul (s : ℝ) (v : E) :
    boundarylessExponential (G := G) I (s • v) =
      boundarylessOneParameterSubgroup (I := I) v (Multiplicative.ofAdd s) := by
  let γ (t : ℝ) := boundarylessOneParameterSubgroup (I := I) (G := G) v (Multiplicative.ofAdd t)
  let η (t : ℝ) :=
    boundarylessOneParameterSubgroup (I := I) (G := G) (s • v) (Multiplicative.ofAdd t)
  have hscaled : IsMIntegralCurve (γ ∘ (· * s))
      (mulInvariantVectorField (I := I) (G := G) (s • v)) := by
    rw [mulInvariantVectorField_smul]
    exact (isMIntegralCurve_boundarylessOneParameterSubgroup v).comp_mul s
  have hη : IsMIntegralCurve η (mulInvariantVectorField (I := I) (G := G) (s • v)) :=
    isMIntegralCurve_boundarylessOneParameterSubgroup _
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (contMDiff_leftInvariantField_one (G := G) I (s • v)) hη hscaled (by simp [η, γ])
  simpa only [η, γ, boundarylessExponential, comp_apply, one_mul] using congrFun h 1

variable [FiniteDimensional ℝ E]

/-- The exponential restricts to a homeomorphism of open neighborhoods of zero and one. -/
theorem exp_chart :
    ∃ q : OpenPartialHomeomorph E G, 0 ∈ q.source ∧
      EqOn (boundarylessExponential I) q q.source := by
  let f := boundarylessExponential (G := G) I
  let A := ContinuousLinearEquiv.refl ℝ E
  have hf := contMDiff_boundarylessExponential (G := G) I
  have hd : HasMFDerivAt 𝓘(ℝ, E) I f 0 A.toContinuousLinearMap :=
    hasMFDerivAt_boundarylessExponential_zero I
  let c := (chartAt H (f 0)).trans I.toHomeomorph.toOpenPartialHomeomorph
  let ψ : E → E := c ∘ f
  let U := f ⁻¹' c.source
  have h0 : f 0 ∈ c.source := ⟨mem_chart_source H (f 0), mem_univ _⟩
  have hU : IsOpen U := c.open_source.preimage hf.continuous
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have hs : ContDiffOn ℝ ∞ ψ U :=
      ((contMDiffOn_extChartAt (I := I) (x := f 0)).comp hf.contMDiffOn (fun _ hz ↦ hz.1)).contDiffOn
    exact hs.contDiffAt (hU.mem_nhds h0)
  have hdψ : HasFDerivAt ψ A.toContinuousLinearMap 0 := by
    have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (f 0))).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at hc
    have h := (hc.comp 0 hd).hasFDerivAt
    change HasFDerivAt ψ ((ContinuousLinearMap.id ℝ E).comp A.toContinuousLinearMap) 0 at h
    rwa [ContinuousLinearMap.id_comp] at h
  let e := (hψ.toOpenPartialHomeomorph ψ hdψ (by simp)).restrOpen U hU
  let q := e.trans c.symm
  have he : (0 : E) ∈ e.source := ⟨hψ.mem_toOpenPartialHomeomorph_source hdψ (by simp), h0⟩
  have hq : (0 : E) ∈ q.source := ⟨he, c.map_source h0⟩
  have hforward : EqOn f q q.source := fun x hx ↦ (c.left_inv hx.1.2).symm
  exact ⟨q, hq, hforward⟩

private theorem eq_of_halves {g h : ℝ → G} (hg : Continuous g) (hh : Continuous h)
    (hg₀ : g 0 = 1) (hh₀ : h 0 = 1) (hgadd : ∀ a b, g (a+b) = g a * g b)
    (hhadd : ∀ a b, h (a+b) = h a * h b)
    (he : ∀ n : ℕ, g ((1/2)^n) = h ((1/2)^n)) : g = h := by
  let S : AddSubgroup ℝ := {
    carrier := {x | g x = h x}
    zero_mem' := hg₀.trans hh₀.symm
    add_mem' := fun {a b} ha hb => (hgadd a b).trans
      ((congrArg₂ (· * ·) ha hb).trans (hhadd a b).symm)
    neg_mem' := by
      intro a ha
      change g a = h a at ha
      change g (-a) = h (-a)
      apply mul_left_cancel (a := g a)
      rw [← hgadd, add_neg_cancel, hg₀, ha, ← hhadd, add_neg_cancel, hh₀] }
  have hS : Dense (S : Set ℝ) := by
    apply S.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨_, he n, by positivity, hn⟩
  funext x
  exact closure_minimal (show (S : Set ℝ) ⊆ {x | g x = h x} from fun _ h => h)
    (isClosed_eq hg hh) (hS x)

set_option maxHeartbeats 800000 in
/-- A continuous one-parameter subgroup of a finite-dimensional real Lie group
with boundaryless model is smooth. -/
theorem smooth (γ : Multiplicative ℝ →ₜ* G) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t => γ (Multiplicative.ofAdd t)) := by
  let g (t : ℝ) := γ (Multiplicative.ofAdd t)
  have hg : Continuous g := γ.continuous.comp continuous_ofAdd
  have h0 : g 0 = 1 := map_one γ
  obtain ⟨q,hq,he⟩ := exp_chart (G := G) I
  have he0 : q 0 = 1 := (he hq).symm.trans (boundarylessExponential_zero I)
  have hq' : g 0 ∈ q.target := by rw [h0, ← he0]; exact q.map_source hq
  let L := q.symm ∘ g
  have hL : ContinuousAt L 0 := (q.continuousAt_symm hq').comp hg.continuousAt
  have hL0 : L 0 = 0 := by simp only [L, comp_apply, h0, ← he0, q.left_inv hq]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ q.target ∧ (2 : ℝ) • L t ∈ q.source := by
    exact (hg.continuousAt.eventually (q.open_target.eventually_mem hq')).and
      ((hL.const_smul (2 : ℝ)).eventually (q.open_source.eventually_mem (by simp [hL0,hq])))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let a := r / 2
  have ha : 0 < a := by unfold a; positivity
  let t (n : ℕ) := a * (1/2)^n
  have hmem (n : ℕ) : g (t n) ∈ q.target ∧ (2 : ℝ) • L (t n) ∈ q.source := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (show 0 < t n by unfold t; positivity)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))) (by unfold a; linarith)
  have hex (n : ℕ) : boundarylessExponential (G := G) I (L (t n)) = g (t n) :=
    (he (q.map_target (hmem n).1)).trans (q.right_inv (hmem n).1)
  have hhalf (n : ℕ) : (2 : ℝ) • L (t (n+1)) = L (t n) := by
    apply q.injOn (hmem (n+1)).2 (q.map_target (hmem n).1)
    rw [← he (hmem (n+1)).2, ← he (q.map_target (hmem n).1)]
    change boundarylessExponential I ((2 : ℝ) • L (t (n+1))) =
      boundarylessExponential (G := G) I (L (t n))
    have hpow := boundarylessExponential_nat_smul (G := G) I 2 (L (t (n+1)))
    norm_num only [Nat.cast_ofNat] at hpow
    rw [hpow, hex, hex, sq]
    change γ _ * γ _ = γ _
    rw [← map_mul, ← ofAdd_add, show t (n+1) + t (n+1) = t n by unfold t; rw [pow_succ]; ring]
  let v := L (t 0)
  have hlog (n : ℕ) : L (t n) = ((1 / 2 : ℝ)^n) • v := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [pow_succ', mul_smul, ← ih, ← hhalf n, smul_smul]
      norm_num
  let η := boundarylessOneParameterSubgroup (G := G) (I := I) v
  let h (s : ℝ) := η (Multiplicative.ofAdd s)
  have heq (s : ℝ) : boundarylessExponential (G := G) I (s • v) = h s := exp_smul I s v
  have hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ h := by
    rw [show h = fun s => boundarylessExponential I (s • v) from funext fun s => (heq s).symm]
    exact (contMDiff_boundarylessExponential I).comp (contDiff_id.smul contDiff_const).contMDiff
  have heq' : (fun s => g (a*s)) = h := by
    refine eq_of_halves (hg.comp (continuous_const.mul continuous_id)) hs.continuous
      (by simp [h0]) (map_one η) ?_ (fun _ _ => map_mul η _ _) ?_
    · intro x y
      rw [mul_add]
      exact map_mul γ _ _
    · intro n
      change g (t n) = _
      rw [← hex, hlog, heq]
  change ContMDiff 𝓘(ℝ, ℝ) I ∞ g
  have heq'' : g = h ∘ (fun x => x / a) := by
    funext x
    rw [← heq', comp_apply, mul_div_cancel₀ _ ha.ne']
  rw [heq'']
  exact hs.comp (contDiff_id.div_const a).contMDiff

end Langlands.TraceFormula.Local.ConstantTerm.Flow
