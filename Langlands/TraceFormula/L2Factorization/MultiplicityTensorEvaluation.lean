import Langlands.TraceFormula.L2Factorization.MultiplicitySpace
import Langlands.TraceFormula.IsotypicTrace.OccurrenceHilbertSum

/-! # Tensor evaluation for a finite-dimensional multiplicity space -/

noncomputable section

open scoped TensorProduct
open Langlands.TraceFormula.IsotypicTrace

set_option autoImplicit false

namespace Langlands.TraceFormula.L2Factorization

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
  (α : G →* (H →L[ℂ] H)) (E W : Submodule ℂ H) [CompleteSpace W]
  (hW : ∀ g, ∀ x ∈ W, α g x ∈ W)
  (hα : ∀ g x y, inner ℂ (α g x) (α g y) = inner ℂ x y)

omit [CompleteSpace W] in
include hα in
/-- Projecting the values of the intertwiners onto a closed real-invariant
subspace transfers the density of their span to that subspace. -/
theorem closure_span_values_of_le
    (F : Submodule ℂ H) [CompleteSpace F] (hFE : F ≤ E)
    (hF : ∀ g, ∀ x ∈ F, α g x ∈ F)
    (hDense : (Submodule.span ℂ (values α E W hW)).topologicalClosure = E) :
    (Submodule.span ℂ (values α F W hW)).topologicalClosure = F := by
  have hFc : IsClosed (F : Set H) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace F›).isClosed
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hFc
    rintro x ⟨T, hT, w, rfl⟩
    exact hT.1 w
  let D := (Submodule.span ℂ (values α F W hW)).topologicalClosure
  have hD : IsClosed (D : Set H) := Submodule.isClosed_topologicalClosure _
  have hspan : Submodule.span ℂ (values α E W hW) ≤ D.comap F.starProjection.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨T, hT, w, rfl⟩
    apply (Submodule.span ℂ (values α F W hW)).le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨F.starProjection ∘L T, ⟨fun z => F.starProjection_apply_mem (T z), ?_⟩, w, rfl⟩
    intro g z
    change F.starProjection (T (restrictAction α W hW g z)) = α g (F.starProjection (T z))
    rw [hT.2 g z]
    exact starProjection_commute α hα F g (hF g) (hF g⁻¹) (T z)
  have hcl := Submodule.topologicalClosure_minimal _ hspan (hD.preimage F.starProjection.continuous)
  rw [hDense] at hcl
  intro x hx
  have hx' : F.starProjection x ∈ D := hcl (hFE hx)
  rwa [F.starProjection_eq_self_iff.mpr hx] at hx'

variable [CompleteSpace E]
  (hWirr : ∀ U : Submodule ℂ H, U ≤ W → IsClosed (U : Set H) →
    (∀ g, ∀ x ∈ U, α g x ∈ U) → U = ⊥ ∨ U = W)
  (w₀ : W) (hw₀ : ‖w₀‖ = 1)

local notation "M" => multiplicitySpace α E W hW hα hWirr w₀ hw₀

/-- Evaluate the intertwiner corresponding to a multiplicity vector on a
vector of the irreducible representation. -/
def multiplicityTensorEvaluation : W ⊗[ℂ] M →ₗ[ℂ] E :=
  TensorProduct.lift
    { toFun := fun w => (evalAt α E W hW hα hWirr w₀ hw₀ w).toLinearMap
      map_add' := fun x y => LinearMap.ext fun m =>
        Subtype.ext (map_add (lift α E W hW hα hWirr w₀ hw₀ m).val x y)
      map_smul' := fun c x => LinearMap.ext fun m =>
        Subtype.ext (map_smul (lift α E W hW hα hWirr w₀ hw₀ m).val c x) }

@[simp]
theorem multiplicityTensorEvaluation_tmul (w : W) (m : M) :
    multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀ (w ⊗ₜ m) =
      evalAt α E W hW hα hWirr w₀ hw₀ w m :=
  TensorProduct.lift.tmul _ _

/-- The real group acts on the first tensor factor. -/
theorem multiplicityTensorEvaluation_real (a : G) (z : W ⊗[ℂ] M) :
    (multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀
      ((restrictAction α W hW a).toLinearMap.rTensor M z) : H) =
      α a (multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul w m =>
    rw [LinearMap.rTensor_tmul, multiplicityTensorEvaluation_tmul,
      multiplicityTensorEvaluation_tmul, evalAt_apply, evalAt_apply]
    exact (lift_mem α E W hW hα hWirr w₀ hw₀ m).2 a w
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

/-- Operators commuting with the real group act through the multiplicity
factor. -/
theorem multiplicityTensorEvaluation_commutant
    (Y : H →L[ℂ] H) (Ym : M →ₗ[ℂ] M) (hYα : ∀ a, Commute Y (α a))
    (hYE : ∀ x ∈ E, Y x ∈ E) (hYm : ∀ m : M, (Ym m : H) = Y m)
    (z : W ⊗[ℂ] M) :
    (multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀ (Ym.lTensor W z) : H) =
      Y (multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul w m =>
    rw [LinearMap.lTensor_tmul, multiplicityTensorEvaluation_tmul,
      multiplicityTensorEvaluation_tmul, evalAt_apply, evalAt_apply]
    let T := lift α E W hW hα hWirr w₀ hw₀ m
    let YT : intertwiners α E W hW :=
      ⟨Y ∘L T.val, comp_mem_intertwiners α E W hW hYα hYE T.2⟩
    have he : lift α E W hW hα hWirr w₀ hw₀ (Ym m) = YT := by
      apply (evalIsometry α E W hW hα hWirr w₀ hw₀).injective
      change (lift α E W hW hα hWirr w₀ hw₀ (Ym m)).val w₀ = Y (T.val w₀)
      rw [lift_apply_w₀, show T.val w₀ = (m : H) from lift_apply_w₀ α E W hW hα hWirr w₀ hw₀ m]
      exact hYm m
    rw [he]
    rfl
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

set_option maxHeartbeats 600000 in
/-- If the multiplicity space is finite-dimensional and the ranges of the
intertwiners span a dense subspace, tensor evaluation is a linear equivalence. -/
def multiplicityTensorEquiv [FiniteDimensional ℂ M]
    (hDense : (Submodule.span ℂ (values α E W hW)).topologicalClosure = E) :
    W ⊗[ℂ] M ≃ₗ[ℂ] E := by
  let e := multiplicityTensorEvaluation α E W hW hα hWirr w₀ hw₀
  let b := stdOrthonormalBasis ℂ M
  let T (m : M) := lift α E W hW hα hWirr w₀ hw₀ m
  let ev (m : M) : W →L[ℂ] E := (T m).val.codRestrict E (T m).2.1
  let recover : E →ₗ[ℂ] W ⊗[ℂ] M := ∑ i,
    ((TensorProduct.mk ℂ W M).flip (b i)).comp ((ev (b i)).adjoint.toLinearMap)
  have hT (m : M) : (T m).val w₀ = (m : H) := lift_apply_w₀ α E W hW hα hWirr w₀ hw₀ m
  have hAdj (i : Fin (Module.finrank ℂ M)) (m : M) (w : W) :
      (ev (b i)).adjoint (ev m w) = b.toBasis.repr m i • w := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right,
      b.coe_toBasis_repr_apply, b.repr_apply_apply]
    change inner ℂ ((T (b i)).val v) ((T m).val w) = inner ℂ (b i) m * inner ℂ v w
    rw [inner_intertwiners α E W hW hα hWirr w₀ hw₀ (T (b i)).2 (T m).2, hT, hT]
    rfl
  have hleft : recover ∘ₗ e = LinearMap.id := by
    ext w m
    change recover (evalAt α E W hW hα hWirr w₀ hw₀ w m) = w ⊗ₜ m
    change recover (ev m w) = w ⊗ₜ m
    simp only [recover, LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      hAdj, LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum]
    exact congrArg (fun z : M => w ⊗ₜ z) (b.toBasis.sum_repr m)
  have hrec (x : W ⊗[ℂ] M) : recover (e x) = x := LinearMap.congr_fun hleft x
  let P : E →L[ℂ] E := ∑ i, ev (b i) ∘L (ev (b i)).adjoint
  have hP (x : E) : P x = e (recover x) := by
    simp only [P, recover, sum_apply, LinearMap.sum_apply, map_sum,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.flip_apply,
      TensorProduct.mk_apply, ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (multiplicityTensorEvaluation_tmul α E W hW hα
      hWirr w₀ hw₀ _ _).symm
  let D := (P - ContinuousLinearMap.id ℂ E).ker
  have hspan : Submodule.span ℂ (values α E W hW) ≤ D.comap E.orthogonalProjectionOnto.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U, hU, w, rfl⟩
    let m := evalPoint α E W hW hα hWirr w₀ hw₀ ⟨U, hU⟩
    have hm : e (w ⊗ₜ m) = ⟨U w, hU.1 w⟩ := by
      apply Subtype.ext
      rw [show e (w ⊗ₜ m) = evalAt α E W hW hα hWirr w₀ hw₀ w m from
        multiplicityTensorEvaluation_tmul α E W hW hα hWirr w₀ hw₀ w m, evalAt_apply]
      change (lift α E W hW hα hWirr w₀ hw₀ m).val w = U w
      rw [show lift α E W hW hα hWirr w₀ hw₀ m = ⟨U, hU⟩ from
        lift_eval α E W hW hα hWirr w₀ hw₀ ⟨U, hU⟩]
    change P (E.orthogonalProjectionOnto (U w)) - E.orthogonalProjectionOnto (U w) = 0
    have hp : E.orthogonalProjectionOnto (U w) = e (w ⊗ₜ m) :=
      (E.orthogonalProjectionOnto_mem_subspace_eq_self ⟨U w, hU.1 w⟩).trans hm.symm
    rw [hp, hP, hrec, sub_self]
  have hclosure := Submodule.topologicalClosure_minimal _ hspan
    ((P - ContinuousLinearMap.id ℂ E).isClosed_ker.preimage E.orthogonalProjectionOnto.continuous)
  rw [hDense] at hclosure
  refine LinearEquiv.ofBijective e ⟨Function.LeftInverse.injective hrec, fun x => ⟨recover x, ?_⟩⟩
  have hx := hclosure x.2
  change P (E.orthogonalProjectionOnto (x : H)) - E.orthogonalProjectionOnto (x : H) = 0 at hx
  rw [E.orthogonalProjectionOnto_mem_subspace_eq_self, hP] at hx
  exact sub_eq_zero.mp hx

@[simp]
theorem multiplicityTensorEquiv_apply_tmul [FiniteDimensional ℂ M]
    (hDense : (Submodule.span ℂ (values α E W hW)).topologicalClosure = E)
    (w : W) (m : M) :
    multiplicityTensorEquiv α E W hW hα hWirr w₀ hw₀ hDense (w ⊗ₜ m) =
      evalAt α E W hW hα hWirr w₀ hw₀ w m :=
  multiplicityTensorEvaluation_tmul α E W hW hα hWirr w₀ hw₀ w m

end Langlands.TraceFormula.L2Factorization
