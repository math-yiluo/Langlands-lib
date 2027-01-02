import Langlands.Analysis.L2SecondDerivative
import Langlands.TraceFormula.TwistedDiscrete.RayExtensionL2
import Langlands.TraceFormula.TwistedDiscrete.EllipticFlow
import Langlands.Global.AdelicL2FiniteVectorDensity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # From pointwise flow derivatives to the weak frame identity -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre
open Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {Y : smoothModel F d} (hG : IsConnectedReductive G)
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "V" => Lp ℂ 2 m
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "U" => canonicalNormOnePullback hG
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "ιi" => ofInfinite F G
local notation "res" => normOneRationalRestriction

/-- Second derivative at the origin along a right flow. -/
def flowSecond (f : A → ℂ) (c : ℝ → M) (x : A) : ℂ :=
  deriv (deriv (fun t => f (adelicFlowPath x c t))) 0

variable {hG} {f w : AdelicGroupPoints F G → ℂ} {c : ℝ → InfiniteAdelicGroupPoints F G}
  {e z : Lp ℂ 2 (canonicalMeasure F G)}

omit [LocallyOfFiniteType G.X.hom] in
theorem flowSecond_invariant (hi : IsLeftInvariantUnder F G R f) (c : ℝ → M) :
    IsLeftInvariantUnder F G R (flowSecond f c) := by
  intro g hg x
  simp only [flowSecond, adelicFlowPath, mul_assoc, hi _ hg]

omit [LocallyOfFiniteType G.X.hom] in
theorem DirectionalFlow.flowSecond_shift (hc : DirectionalFlow hs Y c) (f : A → ℂ) (x : A) (t : ℝ) :
    flowSecond f c (adelicFlowPath x c t) = deriv (deriv (fun s => f (adelicFlowPath x c s))) t := by
  let p (s : ℝ) := f (adelicFlowPath x c s)
  have he : (fun s => f (adelicFlowPath (adelicFlowPath x c t) c s)) = fun s => p (t + s) := by
    funext s
    simp only [p, adelicFlowPath, mul_assoc, hc.2.2.1, map_mul]
  unfold flowSecond
  rw [he, show deriv (fun s => p (t + s)) = fun s => deriv p (t + s) from
    funext (deriv_comp_const_add p t), deriv_comp_const_add, add_zero]

omit [LocallyOfFiniteType G.X.hom] in
private theorem measurable_flow_slice (hm : Measurable f) (hi : IsLeftInvariantUnder F G R f)
    (c : ℝ → M) (t : ℝ) : Measurable (fun q : Q => f (adelicFlowPath q.out.val c t)) := by
  apply LeftCosetSpace.measurable_out_of_invariant_complex Γ (φ := fun x : H =>
    f (adelicFlowPath x.val c t)) (hm.comp (continuous_subtype_val.mul continuous_const).measurable)
  intro g hg x
  change f (g.val * x.val * ιi (c t)) = f (x.val * ιi (c t))
  rw [mul_assoc, hi _ (mem_rationalSubgroup_of_mem_rationalNormOne hg)]

omit [LocallyOfFiniteType G.X.hom] in
/-- The second derivative descends measurably without any continuity requirement
in the finite adelic variables. -/
theorem measurable_flowSecond (hm : Measurable f) (hi : IsLeftInvariantUnder F G R f)
    (hd : ∀ x : H, ContDiff ℝ 2 (fun t => f (adelicFlowPath x.val c t))) :
    Measurable (res (flowSecond f c)) := by
  let p (t : ℝ) (q : Q) := f (adelicFlowPath q.out.val c t)
  have hm' : ∀ t, Measurable (p t) := measurable_flow_slice hm hi c
  exact measurable_timeDerivative (f := fun t q => deriv (fun s => p s q) t)
    (measurable_timeDerivative hm' (fun q => (hd q.out).differentiable (by decide)))
    (fun q => (contDiff_succ_iff_deriv (n := 1) |>.mp (hd q.out)).2.2.differentiable one_ne_zero) 0

private theorem pullback_flow_ae (hs : SmoothOfRelativeDimension d G.X.hom)
    (hi : IsLeftInvariantUnder F G R f) (he : U e =ᵐ[m] res f) (c : ℝ → M) (t : ℝ) :
    U (π₀ (ιi (c t)) e) =ᵐ[m] fun q : Q => f (adelicFlowPath q.out.val (normOneInf hG ∘ c) t) := by
  rw [canonicalNormOnePullback_rightAction]
  refine (normOneL2RightTranslate_ae_of_invariant hG _ _ hi he).trans ?_
  refine Eventually.of_forall fun q => ?_
  change f (q.out.val * normOneEnd hG ((ιi).toMonoidHom (c t))) = _
  rw [(normOneInf_smooth hs hG).2]
  rfl

/-- One directional pairing, tested against an arbitrary Hilbert vector. The
second derivative need only be square-integrable at time zero. -/
theorem DirectionalFlow.coefficient_second (hc : DirectionalFlow hs Y c)
    (hm : Measurable f) (hi : IsLeftInvariantUnder F G R f) (he : U e =ᵐ[m] res f)
    (hd : ∀ x : H, ContDiff ℝ 2 (fun t => f (adelicFlowPath x.val (normOneInf hG ∘ c) t)))
    (hb : MemLp (res (flowSecond f (normOneInf hG ∘ c))) 2 m) (v : E) :
    ∃ g : ℝ → ℂ, (∀ t, HasDerivAt (fun s => ⟪e, π₀ (ιi (c s)) v⟫_ℂ) (g t) t) ∧
      HasDerivAt g ⟪hb.toLp _, U v⟫_ℂ 0 := by
  let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p
  let := smoothChartedSpace F G hs
  let : IsFiniteMeasure m := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let a := normOneInf hG ∘ c
  let y := normOneLift hG (hb.toLp _)
  let p (x : E) (t : ℝ) : V := U (π₀ (ιi (c t)) x)
  have hy : U y =ᵐ[m] res (flowSecond f a) := by
    unfold y
    rw [normOneLift_pullback]
    exact hb.coeFn_toLp
  have cp : Continuous (p y) := (U).continuous.comp ((continuous_canonicalL2RightAction_orbit hG y).comp
    ((ιi).continuous.comp hc.1.continuous))
  have hp (t : ℝ) : (p y t : Q → ℂ) =ᵐ[m] fun q : Q =>
      deriv (deriv (fun s => f (adelicFlowPath q.out.val a s))) t := by
    refine (pullback_flow_ae hs (flowSecond_invariant hi a) hy c t).trans ?_
    exact Eventually.of_forall fun q => (hc.project hG).flowSecond_shift f q.out.val t
  obtain ⟨k, hk, hk'⟩ := exists_hasDerivAt_l2_of_second («A» := p e)
    (measurable_flow_slice hm hi a) (fun q => hd q.out) (pullback_flow_ae hs hi he c) cp hp
  have rev (s : ℝ) : ⟪e, π₀ (ιi (c s)) v⟫_ℂ = ⟪p e (-s), U v⟫_ℂ := by
    unfold p
    rw [LinearIsometry.inner_map_map, ← inner_canonicalL2RightAction hG (ιi (c s))
      (π₀ _ e) v, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← hc.2.2.1,
      add_neg_cancel, hc.2.1, map_one, map_one, Module.End.one_apply]
  refine ⟨fun t => -⟪k (-t), U v⟫_ℂ, fun t => ?_, ?_⟩
  · simp_rw [rev]
    simpa only [inner_zero_right, zero_add, Function.comp_def, neg_smul, one_smul] using
      (((hk (-t)).inner ℂ (hasDerivAt_const (-t) (U v))).scomp t (hasDerivAt_id' t).neg)
  · have h0 : p y (-0) = hb.toLp _ := by
      simp only [p, y, neg_zero, hc.2.1, map_one, Module.End.one_apply, normOneLift_pullback]
    simpa only [Pi.neg_def, h0, inner_zero_right, zero_add, Function.comp_def, neg_smul, one_smul, neg_neg] using
      (((hk' (-0)).inner ℂ (hasDerivAt_const (-0) (U v))).scomp 0 (hasDerivAt_id' (0 : ℝ)).neg).neg

/-- The pointwise frame equation on the norm-one quotient implies the weak
identity for all tests, with independent `L²` checks in each frame direction. -/
theorem hasFrameSecondDerivative_of_flowSecond
    (hm : Measurable f) (hi : IsLeftInvariantUnder F G R f)
    (he : U e =ᵐ[m] res f) (hz : U z =ᵐ[m] res w)
    (hd : ∀ i, ∀ a : ℝ → M, DirectionalFlow hs (normOneTangent hs hG (X i)) a →
      (∀ x : H, ContDiff ℝ 2 (fun t => f (adelicFlowPath x.val a t))) ∧
        MemLp (res (flowSecond f a)) 2 m)
    (hl : ∀ a : Fin n → ℝ → M, (∀ i, DirectionalFlow hs (normOneTangent hs hG (X i)) (a i)) →
      ∀ᵐ q : Q ∂m, ∑ i, flowSecond f (a i) q.out.val = f q.out.val - w q.out.val) :
    HasFrameSecondDerivative hG hs X e z := by
  intro c hc v
  let a (i : Fin n) := normOneInf hG ∘ c i
  have ha (i) : DirectionalFlow hs (normOneTangent hs hG (X i)) (a i) := (hc i).project hG
  let B (i : Fin n) : V := (hd i _ (ha i)).2.toLp _
  choose g hg hg' using fun i => (hc i).coefficient_second hm hi he (hd i _ (ha i)).1
    (hd i _ (ha i)).2 v
  have heq : ∑ i, B i = U e - U z := by
    apply Lp.ext
    refine (Lp.coeFn_fun_finsetSum _ B).trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
    have hB : ∀ᵐ q : Q ∂m, ∀ i, B i q = flowSecond f (a i) q.out.val :=
      ae_all_iff.mpr fun i => (hd i _ (ha i)).2.coeFn_toLp
    filter_upwards [he, hz, hB, hl a ha] with q hq hq' hqB hL
    simp only [Pi.sub_apply, hq, hq', hqB, hL, normOneRationalRestriction]
  refine ⟨fun t => ∑ i, g i t, fun t => HasDerivAt.fun_sum fun i _ => hg i t, ?_⟩
  have hsum : ∑ i, ⟪B i, U v⟫_ℂ = ⟪e, v⟫_ℂ - ⟪z, v⟫_ℂ := by
    rw [← sum_inner, heq, inner_sub_left, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
  rw [← hsum]
  exact HasDerivAt.fun_sum fun i _ => hg' i

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
