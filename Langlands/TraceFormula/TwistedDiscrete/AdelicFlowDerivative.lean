import Langlands.TraceFormula.TwistedDiscrete.EllipticFlow
import Langlands.TraceFormula.TwistedDiscrete.CompactFlowDivergence
import Langlands.Automorphic.GroupSchemeFiniteLevelSlices

/-! # Real adelic differentiation at a fixed finite level -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "B" => FiniteAdelicGroupPoints F G

/-- Smoothness on archimedean slices with prescribed right level at the finite places. -/
def IsRealSmoothAtLevel (hs : SmoothOfRelativeDimension d G.X.hom)
    (L : OpenSubgroup B) (f : A → ℝ) : Prop :=
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  (∀ b : B, ContMDiff I∞ 𝓘(ℝ) ∞ (fun a => f (pair F G a b))) ∧
    ∀ l ∈ L, ∀ g : A, f (g * ofFinite F G l) = f g

/-- Scalar derivative along the right flow at each base point. -/
def realFlowDeriv (c : ℝ → M) (f : A → ℝ) (g : A) : ℝ :=
  deriv (fun t => f (adelicFlowPath g c t)) 0

variable {L : OpenSubgroup (FiniteAdelicGroupPoints F G)} {f u : AdelicGroupPoints F G → ℝ}
  {Y : smoothModel F d} {c : ℝ → InfiniteAdelicGroupPoints F G}

namespace IsRealSmoothAtLevel

theorem ofReal (hf : IsRealSmoothAtLevel hs L f) :
    IsAdelicSmoothFunction F G (fun g => (f g : ℂ)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  have h (b : B) : functionInfiniteSlice F G (fun g => (f g : ℂ)) b ∈ InfinitePlotSmoothFunctions F G :=
    (isPlotSmooth_iff_contMDiff F G hs _).mpr (Complex.ofRealCLM.contMDiff.comp (hf.1 b))
  refine ⟨?_, h, L.toSubgroup, L.isOpen, fun l hl g => congrArg Complex.ofReal (hf.2 l hl g)⟩
  let s (b : B) : InfinitePlotSmoothFunctions F G := ⟨_, h b⟩
  have hfix (b : B) (l : L) : s (b * l.val) = s b := by
    apply Subtype.ext
    funext a
    change (f (pair F G a (b * l.val)) : ℂ) = (f (pair F G a b) : ℂ)
    have hp : pair F G a (b * l.val) = pair F G a b * ofFinite F G l.val := by
      rw [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
    rw [hp, hf.2 l l.property]
  have he : (fun g => (f g : ℂ)) = evaluatePlotSmoothSlices F G s := by
    funext g
    exact congrArg (fun y => (f y : ℂ)) (pair_projections F G g).symm
  rw [he]
  exact continuous_evaluatePlotSmoothSlices F G hs s L hfix

theorem continuous (hf : IsRealSmoothAtLevel hs L f) : Continuous f :=
  Complex.continuous_re.comp hf.ofReal.1

theorem add_const (hf : IsRealSmoothAtLevel hs L f) (a : ℝ) :
    IsRealSmoothAtLevel hs L (fun g => f g + a) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact ⟨fun b => (hf.1 b).add contMDiff_const, fun l hl g => by simp only [hf.2 l hl]⟩

theorem mul (hf : IsRealSmoothAtLevel hs L f) (hu : IsRealSmoothAtLevel hs L u) :
    IsRealSmoothAtLevel hs L (fun g => f g * u g) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact ⟨fun b => (hf.1 b).mul (hu.1 b), fun l hl g => by simp only [hf.2 l hl, hu.2 l hl]⟩

theorem exp (hf : IsRealSmoothAtLevel hs L f) :
    IsRealSmoothAtLevel hs L (fun g => Real.exp (f g)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact ⟨fun b => Real.contDiff_exp.contMDiff.comp (hf.1 b), fun l hl g => by simp only [hf.2 l hl]⟩

theorem sum {J : Type*} [Fintype J] {v : J → A → ℝ} (h : ∀ i, IsRealSmoothAtLevel hs L (v i)) :
    IsRealSmoothAtLevel hs L (fun g => ∑ i, v i g) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hs
  exact ⟨fun b => contMDiff_finsetSum fun i _ => (h i).1 b,
    fun l hl g => Finset.sum_congr rfl fun i _ => (h i).2 l hl g⟩

private theorem slice_deriv (hf : IsRealSmoothAtLevel hs L f) (hc : DirectionalFlow hs Y c)
    (b : B) (a : M) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    realFlowDeriv c f (pair F G a b) =
      (groupDirectionalValue I∞ Y (fun x => (f (pair F G x b) : ℂ)) a).re := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  have h := hasDerivAt_mul_smoothOneParameter c hc.1 hc.2.1 hc.2.2.1
    (fun x => (f (pair F G x b) : ℂ)) (Complex.ofRealCLM.contMDiff.comp (hf.1 b)) a 0
  have ht : (mfderiv 𝓘(ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ M) = Y := hc.2.2.2
  rw [ht, hc.2.1, mul_one] at h
  simp only [realFlowDeriv, adelicFlowPath, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).deriv

theorem flowDeriv (hf : IsRealSmoothAtLevel hs L f) (hc : DirectionalFlow hs Y c) :
    IsRealSmoothAtLevel hs L (realFlowDeriv c f) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  constructor
  · intro b
    simp only [hf.slice_deriv hc]
    exact Complex.reCLM.contMDiff.comp (contMDiff_groupDirectionalValue I∞ Y
      (Complex.ofRealCLM.contMDiff.comp (hf.1 b)))
  intro l hl g
  have he : (fun s => f (adelicFlowPath (g * ofFinite F G l) c s)) =
      fun s => f (adelicFlowPath g c s) := by
    funext s
    have hm : ofFinite F G l * ofInfinite F G (c s) = ofInfinite F G (c s) * ofFinite F G l := by
      simp only [ofFinite_eq_pair, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
    rw [adelicFlowPath, mul_assoc, hm, ← mul_assoc, hf.2 l hl, adelicFlowPath]
  rw [realFlowDeriv, he, realFlowDeriv]

theorem contDiff_path (hf : IsRealSmoothAtLevel hs L f) (hc : DirectionalFlow hs Y c) (g : A) :
    ContDiff ℝ ∞ (fun s => f (adelicFlowPath g c s)) :=
  Complex.reCLM.contDiff.comp (hc.contDiff_adelicFlowPath hf.ofReal g)

theorem hasRightFlowDerivative (hf : IsRealSmoothAtLevel hs L f) (hc : DirectionalFlow hs Y c) :
    HasRightFlowDerivative (fun s => ofInfinite F G (c s)) f (realFlowDeriv c f) := by
  refine ⟨hf.continuous, (hf.flowDeriv hc).continuous, fun g s => ?_⟩
  have hh := ((hf.contDiff_path hc g).differentiable (by simp) s).hasDerivAt
  have he : realFlowDeriv c f (g * ofInfinite F G (c s)) =
      deriv (fun t => f (adelicFlowPath g c t)) s := by
    have ht : (fun t => f (adelicFlowPath (g * ofInfinite F G (c s)) c t)) =
        fun t => f (adelicFlowPath g c (s + t)) := by
      funext t
      rw [adelicFlowPath, adelicFlowPath, hc.2.2.1, map_mul, mul_assoc]
    rw [realFlowDeriv, ht, deriv_comp_const_add (f := fun t => f (adelicFlowPath g c t)), add_zero]
  rw [he]
  exact hh

end IsRealSmoothAtLevel
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
