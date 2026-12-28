import Langlands.Stabilization.TwistedElliptic.AdelicTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Recovering chart coordinates from matrix entries -/

noncomputable section

open Topology Filter Metric
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart

variable {B K : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  [CompleteSpace K] {n d : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
  (c : Chart S M d)

/-- The matrix of entrywise differentials, as a single continuous linear map. -/
def differential : (Fin d → K) →L[K] Matrix (Fin n) (Fin n) K :=
  (Matrix.ofLinearEquiv K).toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (c.deriv i))

theorem differential_strict :
    HasStrictFDerivAt (fun x => M (c.param x)) c.differential 0 := by
  let D : (Fin d → K) →L[K] (Fin n → Fin n → K) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (c.deriv i)
  have hd : HasStrictFDerivAt (fun x i j => M (c.param x) i j) D 0 :=
    hasStrictFDerivAt_pi.mpr fun i => hasStrictFDerivAt_pi.mpr (c.strict i)
  let L : (Fin n → Fin n → K) →L[K] Matrix (Fin n) (Fin n) K :=
    (Matrix.ofLinearEquiv K).toLinearMap.toContinuousLinearMap
  exact (L.hasStrictFDerivAt).comp 0 hd

theorem differential_single (i : Fin d) : c.differential (Pi.single i 1) = c.tangent i := rfl

theorem differential_eq_sum (x : Fin d → K) :
    c.differential x = ∑ i, x i • c.tangent i := by
  simp_rw [← differential_single, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem gram_mulVec (x : Fin d → K) (i : Fin d) :
    c.gram.mulVec x i = Matrix.trace (c.tangent i * c.differential x) := by
  rw [c.differential_eq_sum, Matrix.mul_sum, Matrix.trace_sum]
  simp [Matrix.mulVec, dotProduct, gram, Matrix.trace_smul, mul_comm]

theorem differential_injective (hg : c.gram.det ≠ 0) : Function.Injective c.differential := by
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hg
  funext i
  rw [c.gram_mulVec, c.gram_mulVec, hxy]

/-- A local left inverse to the parametrization in matrix space whose
strict derivative is a left inverse to the differential. -/
theorem exists_retraction (hg : c.gram.det ≠ 0) :
    ∃ (g : Matrix (Fin n) (Fin n) K → (Fin d → K))
      (L : Matrix (Fin n) (Fin n) K →L[K] (Fin d → K)),
      HasStrictFDerivAt g L (M 1) ∧ (∀ x, L (c.differential x) = x) ∧
      ∀ᶠ x in 𝓝 0, g (M (c.param x)) = x := by
  obtain ⟨l, hl⟩ := c.differential.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (c.differential_injective hg))
  let L := l.toContinuousLinearMap
  have hL (x) : L (c.differential x) = x := DFunLike.congr_fun hl x
  let φ := fun x => L (M (c.param x))
  let e := ContinuousLinearEquiv.refl K (Fin d → K)
  have hd : HasStrictFDerivAt φ (e : (Fin d → K) →L[K] (Fin d → K)) 0 := by
    rw [show (e : (Fin d → K) →L[K] (Fin d → K)) = L.comp c.differential from
      ContinuousLinearMap.ext fun x => (hL x).symm]
    exact L.hasStrictFDerivAt.comp 0 c.differential_strict
  have h0 : φ 0 = L (M 1) := by simp [φ, c.origin]
  refine ⟨(hd.localInverse φ e 0) ∘ L, L, ?_, hL, hd.eventually_left_inverse⟩
  have hi := hd.to_localInverse
  rw [h0] at hi
  exact hi.comp _ L.hasStrictFDerivAt

end Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart
