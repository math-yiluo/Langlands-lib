import Langlands.TraceFormula.Ordinary.TruncationExhaustion
import Langlands.TraceFormula.Ordinary.ResidualBasisMass
import Langlands.Global.AdelicSmoothConvolutionApproximation

/-! # Loss of mass under a sequence of truncations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

/-- If the rows of a matrix tend to zero and the columns tend to one along
the cofinite filter, the rows cannot lie in a finite-dimensional space unless
the index set of rows is finite. -/
theorem finite_of_two_limits {I : Type*} (u : I → ℕ → ℝ)
    (hr : ∀ i, Tendsto (u i) atTop (𝓝 0))
    (hc : ∀ n, Tendsto (fun i => u i n) cofinite (𝓝 1))
    (hf : FiniteDimensional ℝ (Submodule.span ℝ (Set.range u))) : Finite I := by
  by_contra h
  have : Infinite I := ⟨h⟩
  let W := Submodule.span ℝ (Set.range u)
  have hclosed : IsClosed (W : Set (ℕ → ℝ)) := W.closed_of_finiteDimensional
  have ht : Tendsto u cofinite (𝓝 (fun _ => (1 : ℝ))) := tendsto_pi_nhds.mpr hc
  have hone : (fun _ : ℕ => (1 : ℝ)) ∈ W :=
    hclosed.mem_of_tendsto ht (Eventually.of_forall fun i => Submodule.subset_span ⟨i, rfl⟩)
  let Z : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f | Tendsto f atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun n => a n + b n) atTop (𝓝 0)
        simpa only [add_zero] using Tendsto.add ha hb
      smul_mem' := by
        intro r a ha
        change Tendsto (fun n => r • a n) atTop (𝓝 0)
        simpa only [smul_zero] using Tendsto.const_smul ha r }
  have hle : W ≤ Z := Submodule.span_le.mpr (Set.range_subset_iff.mpr hr)
  have hlim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := hle hone
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {Y : Fin n → smoothModel F d}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {L : ℝ} (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Y₀" => normOneTangent hs hG ∘ Y

/-- One smooth test approximates all unit eigenrows in the window. A small
frame ball contains a nonempty open set, whose quotient by one of its points
gives a neighbourhood of the identity with twice the displacement bound. -/
theorem exists_smooth_window_approximation (hU : IsCompact (U : Set Hf))
    (hk : HasFrameKernels hs Y U) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : CompactTest F G, ∀ s : ℂ, ‖s‖ ≤ L → ∀ y ∈ discreteEigenblock hs Y₀ π₀ U s,
      ‖y‖ = 1 → ‖canonicalL2IntegratedAction hG f.val f.integrable y - y‖ ≤ ε := by
  obtain ⟨_, -, _, -, _, hk⟩ := hk
  obtain ⟨δ, hδ, b, -, hm, hsupp, -, -⟩ := hk (max 1 ((Real.sqrt L / ε) ^ 2)) (le_max_left _ _)
  have hd : Real.sqrt L * δ ≤ ε / 2 := by
    by_cases h : 0 ≤ δ
    · have hle : Real.sqrt L / ε ≤ Real.sqrt (max 1 ((Real.sqrt L / ε) ^ 2)) :=
        (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
          (Real.sqrt_le_sqrt (le_max_right _ _)))
      have ht := (mul_le_mul_of_nonneg_right hle h).trans hδ
      rw [div_mul_eq_mul_div, div_le_iff₀ hε] at ht
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_ge h)).trans
        (by positivity)
  obtain ⟨a, ha⟩ := exists_ne_zero_of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hV : (fun g : H => a * g) ⁻¹' Function.support b ∈ 𝓝 1 := by
    apply (b.continuous.isOpen_support.preimage (continuous_const.mul continuous_id)).mem_nhds
    change b (a * 1) ≠ 0
    rwa [mul_one]
  obtain ⟨f, ht, hf, hp, hm⟩ := exists_normalizedAdelicTestFunction hs hV
  let t : CompactTest F G := ⟨fun g => (f g : ℂ), ht⟩
  have hi : Integrable f dg := by simpa [t] using t.integrable.re
  refine ⟨t, fun s hsL y hy hn => ?_⟩
  have hag : AgreesOnNormOne hG π₀ := fun _ _ _ => rfl
  have hmoved (x : H) (hx : x ∈ Function.support b) : ‖π₀ x y - y‖ ≤ ε / 2 :=
    (hag.frameBall_le (norm_canonicalL2RightAction hG) hU hn hsL hy (hsupp hx)).trans hd
  refine integratedIsometricAction_sub_le_of_nonnegative dg (canonicalL2BoundedRightAction hG)
    (fun g x => norm_canonicalL2RightAction hG g x)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
    f hi hp hm y ε ?_
  intro g hg
  change ‖π₀ g y - y‖ ≤ ε
  rw [← norm_canonicalL2RightAction hG a (π₀ g y - y), map_sub,
    ← Module.End.mul_apply, ← map_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
    ((add_le_add (hmoved (a * g) (hf (subset_tsupport f hg)))
      ((norm_sub_rev _ _).trans_le (hmoved a ha))).trans (by linarith))

variable {I : Type} {e : I → Lp ℂ 2 (canonicalMeasure F G)}

/-- At a fixed truncation the projected norms tend to zero along a bounded
orthonormal system of eigenrows. -/
theorem tendsto_projected_eigenfamily (hU : IsCompact (U : Set Hf))
    (hk : HasFrameKernels hs Y U) (he : Orthonormal ℂ e)
    (heig : ∀ i, ∃ s : ℂ, ‖s‖ ≤ L ∧ e i ∈ discreteEigenblock hs Y₀ π₀ U s)
    {S : Submodule ℂ E} [CompleteSpace S] (hb : HasBoundedProjectedTests hG S) :
    Tendsto (fun i => ‖S.starProjection (e i)‖) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨f, hf⟩ := exists_smooth_window_approximation hG hU hk L (half_pos hε)
  let A := canonicalL2IntegratedAction hG f.val f.integrable
  have hA : IsCompactOperator (S.starProjection.comp A) :=
    (hilbertSchmidtCompact E S _ (hb.isHilbertSchmidt f)).clm_comp S.subtypeL
  let p (i : I) := ¬dist ‖S.starProjection (e i)‖ 0 < ε
  suffices h : Finite {i // p i} from eventually_cofinite.mpr h
  refine finite_of_isCompactOperator_orthonormal hA (he.comp _ (Subtype.val_injective (p := p)))
    (half_pos hε) fun j => ?_
  obtain ⟨s, hsL, hj⟩ := heig j.val
  have hd : ε ≤ ‖S.starProjection (e j.val)‖ := by
    simpa only [p, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), not_lt] using j.property
  have ha : ‖S.starProjection (A (e j.val) - e j.val)‖ ≤ ε / 2 :=
    (S.norm_starProjection_apply_le _).trans (hf s hsL _ hj (he.1 _))
  rw [map_sub] at ha
  change ε / 2 ≤ ‖S.starProjection (A (e j.val))‖
  linarith [norm_sub_norm_le (S.starProjection (e j.val)) (S.starProjection (A (e j.val))),
    norm_sub_rev (S.starProjection (e j.val)) (S.starProjection (A (e j.val)))]

/-- Squared norm lost by a unit vector upon orthogonal projection. -/
def truncationDefect {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (S : ℕ → Submodule ℂ A) [∀ n, CompleteSpace (S n)] (x : A) (n : ℕ) : ℝ :=
  1 - ‖(S n).starProjection x‖ ^ 2

theorem finite_eigenfamily_of_truncationDefect (hU : IsCompact (U : Set Hf))
    (hk : HasFrameKernels hs Y U) (he : Orthonormal ℂ e)
    (heig : ∀ i, ∃ s : ℂ, ‖s‖ ≤ L ∧ e i ∈ discreteEigenblock hs Y₀ π₀ U s)
    {S : ℕ → Submodule ℂ E} [∀ n, CompleteSpace (S n)]
    (hb : ∀ n, HasBoundedProjectedTests hG (S n))
    (ht : ∀ x : E, Tendsto (fun n => (S n).starProjection x) atTop (𝓝 x))
    (hf : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i => truncationDefect S (e i)))) :
    Finite I := by
  refine finite_of_two_limits _ ?_ ?_ hf
  · intro i
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((ht (e i)).norm.pow 2)
    unfold truncationDefect
    simpa only [he.1 i, one_pow, sub_self] using h
  · intro n
    have hp := tendsto_projected_eigenfamily hG hU hk he heig (hb n)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hp.pow 2)
    simpa only [truncationDefect, zero_pow (by decide : 2 ≠ 0), sub_zero] using h

end Langlands.TraceFormula.Ordinary
