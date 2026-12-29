import Batteries.Tactic.OpenPrivate
import Langlands.TraceFormula.Local.ConstantTerm.ContinuousFlow
import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Langlands.Geometry.Manifold.ExponentialConjugationSlice
import Langlands.Geometry.Manifold.LocalDiffeomorphDescent

/-! # Automatic smoothness of continuous homomorphisms of real Lie groups -/

noncomputable section
open Function Langlands.Geometry.Manifold
open scoped ContDiff Manifold

namespace Langlands.TraceFormula.Local.ConstantTerm.Flow

open private oneParameter oneParameter_smooth product_smooth parameterProduct from
  Langlands.Geometry.Manifold.BoundarylessConjugationSlice
open private localDiffeomorph_of_invertible_mfderiv from
  Langlands.Geometry.Manifold.ExponentialConjugationSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace V M] [LieGroup 𝓘(ℝ,V) ∞ M] [T2Space M]

local notation "IG" => 𝓘(ℝ, E)
local notation "IM" => 𝓘(ℝ, V)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace V := FiniteDimensional.complete ℝ V

private theorem hom_curve (φ : G →ₜ* M) (v : E) :
    ContMDiff 𝓘(ℝ, ℝ) IM ∞ (φ ∘ oneParameter IG v) := by
  let c : Multiplicative ℝ →ₜ* G := {
    toMonoidHom := boundarylessOneParameterSubgroup (I := IG) v
    continuous_toFun := (oneParameter_smooth IG (G := G) v).continuous.comp continuous_toAdd }
  exact smooth IM (φ.comp c)

private theorem hom_product (φ : G →ₜ* M) {n : ℕ} (v : Fin n → E) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) IM ∞ (φ ∘ parameterProduct IG v) := by
  have h := product_smooth IM
    ((List.finRange n).map fun i (t : Fin n → ℝ) => φ (oneParameter IG (v i) (t i))) (by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro i
      exact (hom_curve φ (v i)).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contMDiff)
  simpa only [comp_def, parameterProduct, map_list_prod, List.map_map] using h

set_option maxHeartbeats 800000 in
/-- A continuous homomorphism between finite-dimensional real Lie groups is smooth. -/
theorem smooth_hom (φ : G →ₜ* M) : ContMDiff IG IM ∞ φ := by
  let F := (⊤ : Submodule ℝ E)
  let p := subspaceParameterProduct IG (G := G) F
  let A : F ≃L[ℝ] E := (Submodule.topEquiv : F ≃ₗ[ℝ] E).toContinuousLinearEquiv
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hp := contMDiff_subspaceParameterProduct IG (G := G) F
  have hd : HasMFDerivAt 𝓘(ℝ, F) IG p 0 A.toContinuousLinearMap :=
    hasMFDerivAt_subspaceParameterProduct IG F
  have he := localDiffeomorph_of_invertible_mfderiv IG (A := A) hp hd
  let b := Module.finBasis ℝ F
  let L := b.equivFun.toContinuousLinearEquiv
  have hcomp : ContMDiff 𝓘(ℝ, F) IM ∞ (φ ∘ p) :=
    (hom_product φ (fun i => (b i : E))).comp L.contDiff.contMDiff
  have h := contMDiffAt_of_comp_localDiffeomorph p φ 0 he (hcomp 0)
  rw [show p 0 = 1 from subspaceParameterProduct_zero IG F] at h
  intro g
  have hleft : ContMDiff IG IG ∞ (fun x : G => g⁻¹ * x) := contMDiff_const.mul contMDiff_id
  have h' : ContMDiffAt IG IM ∞ (fun x => φ (g⁻¹ * x)) g :=
    ContMDiffAt.comp g (by simpa using h : ContMDiffAt IG IM ∞ φ (g⁻¹ * g)) (hleft g)
  have h'' : ContMDiffAt IG IM ∞ (fun x => φ g * φ (g⁻¹ * x)) g := contMDiffAt_const.mul h'
  simpa only [← map_mul, mul_inv_cancel_left] using h''

end Langlands.TraceFormula.Local.ConstantTerm.Flow
