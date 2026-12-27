import Langlands.TraceFormula.TwistedDiscrete.ConstantTermElliptic
import Langlands.TraceFormula.TwistedDiscrete.EigenrowDisplacement

/-! # The elliptic action in terms of adelic flows -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Geometry.Manifold
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {d n : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The right flow through an adelic point, keeping its finite component fixed. -/
def adelicFlowPath (g : A) (c : ℝ → M) (s : ℝ) : A := g * ofInfinite F G (c s)

variable {Y : smoothModel F d} {c : ℝ → InfiniteAdelicGroupPoints F G} {φ : AdelicGroupPoints F G → ℂ}

theorem DirectionalFlow.adelicFlowPath_zero (hc : DirectionalFlow hs Y c) (g : A) :
    adelicFlowPath g c 0 = g := by rw [adelicFlowPath, hc.2.1, map_one, mul_one]

private theorem flow_slice (g : A) (c : ℝ → M) (φ : A → ℂ) :
    (fun s => φ (adelicFlowPath g c s)) =
      fun s => functionInfiniteSlice F G φ (finite F G g) (infinite F G g * c s) := by
  funext s
  change φ (g * ofInfinite F G (c s)) = φ (pair F G _ _)
  rw [ofInfinite_eq_pair, ← mul_one (finite F G g), ← pair_mul, pair_projections]

theorem DirectionalFlow.contDiff_adelicFlowPath (hc : DirectionalFlow hs Y c)
    (hφ : IsAdelicSmoothFunction F G φ) (g : A) :
    ContDiff ℝ ∞ (fun s => φ (adelicFlowPath g c s)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  rw [flow_slice, ← contMDiff_iff_contDiff]
  have hf : ContMDiff I∞ IC ∞ (functionInfiniteSlice F G φ (finite F G g)) :=
    (isPlotSmooth_iff_contMDiff F G hs _).mp (hφ.2.1 _)
  exact hf.comp (contMDiff_const.mul hc.1)

private theorem DirectionalFlow.second_deriv (hc : DirectionalFlow hs Y c)
    (hφ : IsAdelicSmoothFunction F G φ) (g : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    let f := functionInfiniteSlice F G φ (finite F G g)
    deriv (deriv (fun s => φ (adelicFlowPath g c s))) 0 =
      groupDirectionalValue I∞ Y (groupDirectionalValue I∞ Y f) (infinite F G g) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let f := functionInfiniteSlice F G φ (finite F G g)
  have hf : ContMDiff I∞ IC ∞ f := (isPlotSmooth_iff_contMDiff F G hs _).mp (hφ.2.1 _)
  have step (u : M → ℂ) (hu : ContMDiff I∞ IC ∞ u) (s : ℝ) :
      deriv (fun t => u (infinite F G g * c t)) s = groupDirectionalValue I∞ Y u (infinite F G g * c s) := by
    have ht : (mfderiv 𝓘(ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ M) = Y := hc.2.2.2
    have h := hasDerivAt_mul_smoothOneParameter c hc.1 hc.2.1 hc.2.2.1 u hu (infinite F G g) s
    rw [ht] at h
    exact h.deriv
  rw [flow_slice]
  rw [funext (step f hf), step _ (contMDiff_groupDirectionalValue I∞ Y hf), hc.2.1, mul_one]

/-- Evaluate the elliptic action using any smooth one-parameter subgroups
with the prescribed tangents. -/
theorem sliceEllipticAction_flow (hc : AdelicDifferentialCommutator F G hs)
    {X : Fin n → smoothModel F d} {a : Fin n → ℝ → InfiniteAdelicGroupPoints F G}
    (ha : ∀ i, DirectionalFlow hs (X i) (a i)) (hφ : IsAdelicSmoothFunction F G φ) (g : A) :
    sliceEllipticAction hs hc X hφ g = φ g -
      ∑ i, deriv (deriv (fun s => φ (adelicFlowPath g (a i) s))) 0 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : LieGroup I∞ (minSmoothness ℝ 3) M := LieGroup.of_le (n := ∞) (by simp)
  let f := adelicSmoothSlice hφ (finite F G g)
  change (plotSmoothEnvelopingAction F G hs hc (ellipticElement hs X) f).val (infinite F G g) = _
  simp only [ellipticElement, signedSquares, Finset.sum_empty, smul_zero, sub_zero,
    map_sub, map_one, map_sum, pow_two, map_mul, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum,
    plotSmoothEnvelopingAction_real_generator, Pi.sub_apply, Finset.sum_apply]
  congr 1
  · exact congrArg φ (pair_projections F G g)
  exact Finset.sum_congr rfl fun i _ => ((ha i).second_deriv hφ g).symm

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
