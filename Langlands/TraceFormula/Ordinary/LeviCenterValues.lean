import Langlands.TraceFormula.Ordinary.ScalarRestriction
import Langlands.Automorphic.GroupSchemePlotSmoothRightCovariance
import Langlands.Automorphic.GroupSchemeCentralCurveAction
import Langlands.Global.AdelicProperParabolicCentralRay

/-! Left split translations via the enveloping center of a Levi. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry NumberField
open scoped Classical CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] {d : ℕ} (hs : SmoothOfRelativeDimension d M.X.hom)
  (hc : AdelicDifferentialCommutator F M hs) {X : Type*}

local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "S" => InfinitePlotSmoothFunctions F M
local notation "Z" => AdelicEnvelopingCenter F M hs
local notation "D" => plotSmoothCenterAction F M hs hc
local notation "IM" => 𝓘(ℝ, smoothModel F d)

/-- Apply a central operator to the Levi slice at each point and evaluate
at the identity. -/
def leviCenterValues (v : X → S) : Z →ₗ[ℂ] (X → ℂ) where
  toFun z x := (D z (v x)).val 1
  map_add' z z' := by
    funext x
    rw [map_add, LinearMap.add_apply]
    rfl
  map_smul' c z := by
    funext x
    rw [map_smul, LinearMap.smul_apply]
    rfl

variable (hM : IsConnectedReductive M) (v : X → InfinitePlotSmoothFunctions F M)
  (j : InfiniteAdelicGroupPoints F M → X → X)
  (hj : ∀ x, j 1 x = x) (hv : ∀ m x n, (v (j m x)).val n = (v x).val (n * m))

include hM hv in
private theorem leviCenterValues_translate (z : Z) (m : M∞) (x : X) :
    leviCenterValues hs hc v z (j m x) = (D z (v x)).val m := by
  let R := M.plotSmoothRightAction (CommAlgCat.of F (InfiniteAdeleRing F))
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  have he : v (j m x) = R m (v x) := Subtype.ext (funext (hv m x))
  have hD : R m (D z (v x)) = D z (R m (v x)) :=
    plotSmoothCenterAction_rightTranslation F M hs hc hM m z (v x)
  change (D z (v (j m x))).val 1 = _
  rw [he, ← hD]
  change (D z (v x)).val (1 * m) = _
  rw [one_mul]

include hM hj hv in
/-- If the central operator values span a finite-dimensional space, then
that space contains every evaluation along the positive split component. -/
theorem exists_positive_evaluation_mem_range
    [FiniteDimensional ℂ (LinearMap.range (leviCenterValues hs hc v))]
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M}
    (ha : IsSplitComponent a) (u : intrinsicSubgroup F A) :
    ∃ m : M∞, ofInfinite F M m = positivePointMap F M A a u ∧
      (fun x => (v x).val m) ∈ LinearMap.range (leviCenterValues hs hc v) := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hs
  let := smoothLieGroup F M hs
  let : LieGroup IM (minSmoothness ℝ 3) M∞ := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨c, b, hsm, h0, hadd, hcomm, hmap, hlog⟩ := exists_smooth_splitComponentRay a hs ha
    (characterLog F A.toGrp u.val)
  have hb : b 1 = u := by
    obtain ⟨I, _, ⟨e⟩⟩ := ha.1.1.1
    let : Fintype I := Fintype.ofFinite _
    apply (positiveLogEquiv F A I e).injective
    exact congrArg Multiplicative.ofAdd ((hlog 1).trans (one_smul ℝ _))
  refine ⟨c 1, by rw [hmap, hb], ?_⟩
  let w : Z := ⟨UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv 𝓘(ℝ, ℝ) IM c 0 (1 : ℝ))),
    centralCurveEnveloping F M hs hM c hsm h0 hcomm⟩
  let Ψ := leviCenterValues hs hc v
  have ht (z : Z) (m : M∞) (x : X) : Ψ z (j m x) = (D z (v x)).val m :=
    leviCenterValues_translate hs hc hM v j hv z m x
  have hd (z : Z) (x : X) (s : ℝ) :
      HasDerivAt (fun t => Ψ z (j (c t) x)) (Ψ (w * z) (j (c s) x)) s := by
    simp only [ht, map_mul, Module.End.mul_apply]
    let f := D z (v x)
    have hf : ContMDiff IM 𝓘(ℝ, ℂ) ∞ f.val := (isPlotSmooth_iff_contMDiff F M hs _).mp f.property
    have hder := hasDerivAt_mul_smoothOneParameter c hsm h0 hadd f.val hf 1 s
    simp only [one_mul] at hder
    have hw : D w = plotSmoothDifferential F M hs (mfderiv 𝓘(ℝ, ℝ) IM c 0 (1 : ℝ)) :=
      plotSmoothEnvelopingAction_real_generator F M hs hc _
    rw [hw]
    exact hder
  have h := comp_mem_range_of_derivative Ψ (fun x t => j (c t) x)
    (fun x => by rw [h0, hj]) w hd 1 1
  simpa only [ht, map_one, Module.End.one_apply] using h

end Langlands.TraceFormula.Ordinary
