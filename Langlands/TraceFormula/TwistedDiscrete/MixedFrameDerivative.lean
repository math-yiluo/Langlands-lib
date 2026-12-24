import Langlands.Analysis.TruncationDisplacement
import Langlands.TraceFormula.TwistedDiscrete.CompressedFrameCount

/-! # Mixed derivatives of finite combinations of smooth eigenrows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff Matrix.Norms.Operator
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The sum of second derivatives in the frame is represented weakly by
`x - z`. This allows arbitrary test vectors in the second slot. -/
def HasFrameSecondDerivative (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (x z : E) : Prop :=
  ∀ c : Fin n → ℝ → M, (∀ i, DirectionalFlow hs (X i) (c i)) → ∀ v : E,
    ∃ g : ℝ → ℂ, (∀ t, HasDerivAt (fun s => ∑ i, ⟪x, π₀ (ofInfinite F G (c i s)) v⟫_ℂ) (g t) t) ∧
      HasDerivAt g (⟪x, v⟫_ℂ - ⟪z, v⟫_ℂ) 0

variable {hG} {x z : Lp ℂ 2 (canonicalMeasure F G)}

theorem SmoothEigenrow.frameSecondDerivative {s : ℝ}
    (hx : SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ x s) :
    HasFrameSecondDerivative hG hs X x ((s : ℂ) • x) := by
  intro c hc v
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let Y := normOneTangent hs hG ∘ X
  let a (i : Fin n) := normOneInf hG ∘ c i
  have ha (i : Fin n) : DirectionalFlow hs (Y i) (a i) := (hc i).project hG
  let f := twistedOrbit π₀ 1 x v
  have hf : ContMDiff I∞ IC ∞ f := hx.1 v
  have he (i : Fin n) (t : ℝ) : f (a i t) = ⟪x, π₀ (ofInfinite F G (c i t)) v⟫_ℂ := by
    have hp : π₀ (ofInfinite F G (a i t)) v = π₀ (ofInfinite F G (c i t)) v :=
      (congrArg (fun g => π₀ g v) ((normOneInf_smooth hs hG).2 (c i t)).symm).trans
        (canonical_action_projection hG _ v)
    simp only [f, twistedOrbit, MonoidHom.one_apply, Circle.coe_one, one_mul, hp]
  have step (i : Fin n) (g : M → ℂ) (hg : ContMDiff I∞ IC ∞ g) (u : ℝ) :
      HasDerivAt (fun t => g (a i t)) (orbitD hs (Y i) g (a i u)) u := by
    have hi := ha i
    have hy : (mfderiv 𝓘(ℝ) I∞ (a i) 0 (1 : ℝ) : GroupLieAlgebra I∞ M) = Y i := hi.2.2.2
    have hd := hasDerivAt_mul_smoothOneParameter (a i) hi.1 hi.2.1 hi.2.2.1 g hg 1 u
    simp only [one_mul, hy] at hd
    exact hd
  refine ⟨fun t => ∑ i, orbitD hs (Y i) f (a i t), fun t => ?_, ?_⟩
  · simp_rw [← he]
    exact HasDerivAt.fun_sum fun i _ => step i f hf t
  · have hval : ⟪x, v⟫_ℂ - ∑ i, orbitD hs (Y i) (orbitD hs (Y i) f) 1 =
        (s : ℂ) * ⟪x, v⟫_ℂ := by
      simpa only [ellipticValue, twistedOrbit_one, f, Y] using hx.2 v
    rw [inner_smul_left, Complex.conj_ofReal, ← hval, sub_sub_cancel]
    apply HasDerivAt.fun_sum
    intro i _
    have h := step i _ (contMDiff_groupDirectionalValue I∞ (Y i) hf) 0
    rw [(ha i).2.1] at h
    exact h

/-- The pairing identity is stable under finite linear combinations even for
rows belonging to different eigenvalues. -/
theorem HasFrameSecondDerivative.linearCombination {I : Type*} [Fintype I]
    {e w : I → E} (h : ∀ i, HasFrameSecondDerivative hG hs X (e i) (w i)) (a : I → ℂ) :
    HasFrameSecondDerivative hG hs X (Fintype.linearCombination ℂ e a)
      (Fintype.linearCombination ℂ w a) := by
  intro c hc v
  choose g hg hg' using fun i => h i c hc v
  refine ⟨fun t => ∑ i, star (a i) * g i t, fun t => ?_, ?_⟩
  · simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left, Complex.star_def]
    conv => arg 1; ext s; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact HasDerivAt.fun_sum fun i _ => (hg i t).const_mul _
  · simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left, Complex.star_def,
      ← Finset.sum_sub_distrib, ← mul_sub]
    exact HasDerivAt.fun_sum fun i _ => (hg' i).const_mul _

/-- The projected displacement estimate for the canonical right action. The
energy is paired against the projected vector, and only the original vector
has to satisfy the mixed derivative identity. -/
theorem HasFrameSecondDerivative.frameDisplacement
    (h : HasFrameSecondDerivative hG hs X x z) {S : Submodule ℂ E} {v : E}
    (hv : v ∈ S) (hb : ∀ i (c : ℝ → M), DirectionalFlow hs (X i) c →
      HasNegligibleBoundary S (fun t y => π₀ (ofInfinite F G (c t)) y) (x - v))
    {R : ℝ} (hR : 0 < R) (he : (⟪z, v⟫_ℂ).re ≤ R ^ 2 * ‖v‖ ^ 2) :
    FrameDisplacement hG hs X (3 * R) v := by
  intro i curve hcurve t
  by_cases hv0 : v = 0
  · simp [hv0]
  choose a ha using fun j => exists_directionalFlow hs (X j)
  let c := Function.update a i curve
  have hc (j : Fin n) : DirectionalFlow hs (X j) (c j) := by
    by_cases hij : j = i
    · simpa [c, hij] using hcurve
    · simpa [c, hij] using ha j
  let U (j : Fin n) (r : ℝ) (y : E) := π₀ (ofInfinite F G (c j r)) y
  have h0 (j : Fin n) : U j 0 v = v := by
    simp only [U, (hc j).2.1, map_one, Module.End.one_apply]
  have hU (j : Fin n) (s : ℝ) : ‖U j s v‖ = ‖v‖ := norm_canonicalL2RightAction hG _ _
  have hm (j : Fin n) (s u : ℝ) :
      ‖U j (s + u) v - v‖ ≤ ‖U j s v - v‖ + ‖U j u v - v‖ := by
    unfold U
    rw [(hc j).2.2.1, map_mul]
    exact norm_move_mul_le (norm_canonicalL2RightAction hG) v _ _
  obtain ⟨g, hg, hg'⟩ := h c hc v
  let f (s : ℝ) := (∑ j, ⟪x, U j s v⟫_ℂ).re
  have hf (s : ℝ) : HasDerivAt f (g s).re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg s)
  have hd : HasDerivAt (deriv f) (⟪x, v⟫_ℂ - ⟪z, v⟫_ℂ).re 0 := by
    rw [show deriv f = _ from funext fun s => (hf s).deriv]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg'
  have hnv := norm_pos_iff.mpr hv0
  have ha' : 0 < deriv (deriv f) 0 + (R * ‖v‖) ^ 2 := by
    have hor := (S.mem_orthogonal' _).mp (hb i curve hcurve).1 v hv
    rw [inner_sub_left, sub_eq_zero] at hor
    have hv' : (⟪x, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [hor]; exact inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hd.deriv, Complex.sub_re, hv', mul_pow]
    linarith [sq_pos_of_pos hnv]
  have hb' (j : Fin n) : HasNegligibleBoundary S (U j) (x - v) := hb j _ (hc j)
  have hh := HasNegligibleBoundary.displacement hb' hv h0 hU hm (mul_pos hR hnv)
    (f := f) (fun s => Complex.re_sum _ _) (fun s => (hf s).differentiableAt)
    hd.differentiableAt ha' i t
  simp only [U, c, Function.update_self] at hh
  exact hh.trans_eq (by ring)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
