import Langlands.TraceFormula.Ordinary.MultiplierProjection
import Langlands.TraceFormula.Ordinary.Invariant

/-! # Descent and the strip supremum in the multiplier convergence estimate -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

open MeasureTheory Filter Topology Langlands.Stabilization.Ordinary.Spectral.Multiplier
open scoped Classical

namespace Langlands.TraceFormula.Ordinary

variable {V A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group A]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (ρ : A →* V ≃ₗᵢ[ℝ] V)

/-- Supremum in (3.3), set to zero for an empty tail strip. -/
def stripSup (r R : ℝ) (g : V → ℂ) : ℝ :=
  sSup (insert 0 {x | ∃ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ ∧
    x = ‖laplace g y.z‖})

variable {ρ}

theorem stripSup_spec {r R N : ℝ} (hr : 0 ≤ r) {g : V → ℂ} (hg : BoundedTest ρ N g) :
    0 ≤ stripSup ρ r R g ∧ TailBound ρ r R g (stripSup ρ r R g) := by
  let s := insert (0 : ℝ) {x | ∃ y : HermitianStrip ρ r, R ≤ ‖Complex.imCLM.comp y.z‖ ∧
    x = ‖laplace g y.z‖}
  have hs : BddAbove s := by
    refine ⟨∫ v, Real.exp (r * N) * ‖g v‖, ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨y, _, rfl⟩
    · exact integral_nonneg fun _ => by positivity
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi := hg.smooth.continuous.integrable_of_hasCompactSupport hg.compact (μ := volume)
    refine integral_mono (laplace_integrable hg.smooth.continuous hg.compact y.z).norm
      (hi.norm.const_mul _) fun v => ?_
    rw [norm_mul, Complex.norm_exp]
    by_cases hv : g v = 0
    · simp [hv]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((y.bound v).trans (mul_le_mul_of_nonneg_left (hg.bound v hv) hr))) (norm_nonneg _)
  exact ⟨le_csSup hs (Set.mem_insert _ _), fun y hy =>
    le_csSup hs (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)⟩

/-- An envelope yields the inequality at the supremum itself, also for
multipliers whose transform vanishes on the tail. -/
theorem stripSup_bound {d : ℝ → (V → ℂ) → ℂ} {C k r R N : ℝ} (h : Envelope ρ d C k r)
    (hR : 0 < R) (hN : 0 < N) {g : V → ℂ} (hg : BoundedTest ρ N g) :
    Summable (fun t : Set.Ioi R => ‖d t.val g‖) ∧
    ∑' t : Set.Ioi R, ‖d t.val g‖ ≤ C * Real.exp (k * N) * stripSup ρ r R g := by
  obtain ⟨h0, ht⟩ := stripSup_spec (R := R) h.width hg
  have hu (x : ℝ) (hx : 0 < x) := h.abs_sum hR hN hg (add_pos_of_nonneg_of_pos h0 hx)
    (fun y hy => (ht y hy).trans (le_add_of_nonneg_right hx.le))
  refine ⟨(hu 1 one_pos).1, ?_⟩
  have hlim : Tendsto (fun x : ℝ => C * Real.exp (k * N) * (stripSup ρ r R g + x))
      (𝓝[>] 0) (𝓝 (C * Real.exp (k * N) * stripSup ρ r R g)) := by
    simpa only [ContinuousWithinAt, add_zero] using
      (show Continuous (fun x : ℝ => C * Real.exp (k * N) * (stripSup ρ r R g + x))
      by fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun x hx => (hu x hx).2)

private theorem estimate_congr {d e : ℝ → (V → ℂ) → ℂ} (h : Estimate ρ d)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → ∀ t, d t g = e t g) :
    Estimate ρ e := by
  obtain ⟨C, k, r, h⟩ := h
  refine ⟨C, k, r, h.cost, h.growth, h.width, ?_, ?_⟩
  · intro R
    obtain ⟨s, hs⟩ := h.finite R
    exact ⟨s, fun N hN g hg t ht ht' hne => hs N hN g hg t ht ht'
      (by rwa [he N hN g hg t])⟩
  · intro R hR N hN g hg U hU hu s hs
    simpa only [he N hN g hg] using h.tail R hR N hN g hg U hU hu s hs

namespace LeviInputs.Level

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} (W : L.Transforms) (P : B.Spectra) (ρ)

/-- Families of level tests with estimates on norm-one lifts, closed
under the weighted maps in the image of the ordinary transforms. -/
structure MultiplierDescent where
  families : ∀ N, Set ((V → ℂ) → L.Tests N)
  lifts : ∀ N, ∀ f ∈ families N, ∃ u : (V → ℂ) → (B.group N).A.D.normOne,
    (∀ b : ℝ, 0 < b → ∀ g, BoundedTest ρ b g →
      (B.group N).A.project (u g) = ((L.atLevi N).adelic (f g)).val) ∧
    ∃ C k r, (P N).LabelEnvelope ρ u C k r
  closed : ∀ N, ∀ f ∈ families N, ∀ M (h : M < N), ∃ v ∈ families M,
    ∀ b : ℝ, 0 < b → ∀ g, BoundedTest ρ b g →
      W.trace M (v g) = (W.weighted N M h (f g)).val

namespace MultiplierDescent

variable {W P ρ} (D : MultiplierDescent ρ W P)
  (hJ : ∀ M, ∀ a : (B.group M).A.D.normOne,
    HasSum (fun i => (P M).terms.J i a) ((B.group M).T.normOneJ a.val))
  (hf : ∀ N M : S.Levi, M < N → ∀ t (x y : L.Tests M), W.trace M x = W.trace M y →
    invariantAtOn W P t M x = invariantAtOn W P t M y)

include hJ hf in
theorem estimate (N : S.Levi) (f : (V → ℂ) → L.Tests N) (h : f ∈ D.families N) :
    Estimate ρ (fun t g => invariantAtOn W P t N (f g)) := by
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    obtain ⟨u, hu, c, k, r, he⟩ := D.lifts N f h
    have hj : Estimate ρ (fun t g => (B.group N).JAt (P N) (L.atLevi N) t (f g)) :=
      ⟨c, k, r, he.project (hJ N) hu⟩
    simp only [invariantAtOn_eq W P _ N]
    refine hj.sub (Estimate.sum Finset.univ _ ?_)
    intro M _
    by_cases hm : M < N
    · simp only [dite_eq_left hm]
      obtain ⟨v, hv, hv'⟩ := D.closed N f h M hm
      refine (estimate_congr (ih M hm v hv) ?_).scale (S.weight N M)
      intro b hb g hg t
      exact hf N M hm t _ _ ((hv' b hb g hg).trans (W.trace_phi N M hm _).symm)
    · simp only [dite_eq_right hm]
      simpa only [zero_mul] using hj.scale 0

include hJ hf in
/-- The two convergence assertions with an explicit tail supremum. -/
theorem convergence (a : L.Tests S.ambient) (f : (V → ℂ) → L.Tests S.ambient)
    (h : f ∈ D.families S.ambient) :
    HasSum (fun t => invariantAt W P t a) (invariant W a) ∧
    Summable (fun t => ‖invariantAt W P t a‖) ∧
    ∃ C k r : ℝ, Envelope ρ (fun t g => invariantAt W P t (f g)) C k r ∧
      ∀ R : ℝ, 0 < R → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
        ∑' t : Set.Ioi R, ‖invariantAt W P t.val (f g)‖ ≤
          C * Real.exp (k * N) * stripSup ρ r R g := by
  obtain ⟨C, k, r, he⟩ := D.estimate hJ hf S.ambient f h
  exact ⟨hasSum_invariantAt W P hJ a, summable_norm_invariantAt W P hJ a,
    C, k, r, he, fun _ hR _ hN _ hg => (stripSup_bound he hR hN hg).2⟩

end MultiplierDescent
end LeviInputs.Level
end Langlands.TraceFormula.Ordinary
