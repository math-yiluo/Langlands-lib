import Langlands.Stabilization.TwistedElliptic.TraceDensityCalibration

/-! # Recognizing new trace-density parameters by their differential -/

noncomputable section

open Filter Metric Topology
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart

variable {B K : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  [CompleteSpace K] {n d e : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
  (c : Chart S M d)

private theorem open_of_coordinates {f : (Fin e → K) → S}
    {g : (Fin e → K) → (Fin d → K)} (L : (Fin e → K) ≃L[K] (Fin d → K))
    (hg : HasStrictFDerivAt g L.toContinuousLinearMap 0) (h0 : g 0 = 0)
    (he : ∀ᶠ x in 𝓝 0, f x = c.param (g x)) :
    ∃ r : ℝ, 0 < r ∧ IsOpenEmbedding (fun x : ball (0 : Fin e → K) r => f x.val) := by
  let u := hg.toOpenPartialHomeomorph g
  have hu : u.source ∈ 𝓝 0 := u.open_source.mem_nhds hg.mem_toOpenPartialHomeomorph_source
  have ht : Tendsto g (𝓝 0) (𝓝 0) := h0 ▸ hg.continuousAt.tendsto
  change {x | f x = c.param (g x)} ∈ 𝓝 (0 : Fin e → K) at he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hu (inter_mem (ht (ball_mem_nhds _ c.positive)) he))
  let V := ball (0 : Fin e → K) r
  have hs' : V ⊆ u.source := fun _ hx => (hs hx).1
  let g' : V → ball (0 : Fin d → K) c.radius := fun x => ⟨g x, (hs x.property).2.1⟩
  have hg' : IsOpenEmbedding g' := by
    apply (IsOpenEmbedding.of_comp_iff g' isOpen_ball.isOpenEmbedding_subtypeVal).mp
    exact u.isOpenEmbedding_restrict.comp
      (IsOpenEmbedding.inclusion hs' (isOpen_ball.preimage continuous_subtype_val))
  refine ⟨r,hr,?_⟩
  have hfun : (fun x : V => f x.val) =
      (fun y : ball (0 : Fin d → K) c.radius => c.param y.val) ∘ g' :=
    funext fun x => (hs x.property).2.2
  rw [hfun]
  exact c.chart.comp hg'

private theorem open_of_differential (hc : c.gram.det ≠ 0) {f : (Fin e → K) → S}
    (hf : ContinuousAt f 0) (h0 : f 0 = 1) (L : (Fin e → K) ≃L[K] (Fin d → K))
    (hd : HasStrictFDerivAt (fun x => M (f x)) (c.differential.comp L.toContinuousLinearMap) 0) :
    ∃ r : ℝ, 0 < r ∧ IsOpenEmbedding (fun x : ball (0 : Fin e → K) r => f x.val) := by
  obtain ⟨g,P,hg,hP,hi⟩ := c.exists_retraction hc
  have h1 : g (M 1) = 0 := by simpa [c.origin] using hi.self_of_nhds
  have hg' : HasStrictFDerivAt g P (M (f 0)) := by rw [h0]; exact hg
  have ht : Tendsto f (𝓝 0) (𝓝 1) := h0 ▸ hf.tendsto
  apply c.open_of_coordinates (g := fun x => g (M (f x))) L
  · convert hg'.comp 0 hd using 1
    exact ContinuousLinearMap.ext fun x => (hP (L x)).symm
  · rw [h0]; exact h1
  · filter_upwards [ht (c.image_mem_nhds hi)] with x hx
    obtain ⟨y,hy,hy'⟩ := hx
    change g (M (c.param y)) = y at hy
    rw [← hy',hy]

/-- A continuous family at the identity with the same strict matrix
differential up to a linear isomorphism is again a nondegenerate chart. -/
theorem reparametrize (hc : c.gram.det ≠ 0) {f : (Fin e → K) → S}
    (hf : ContinuousAt f 0) (h0 : f 0 = 1) (L : (Fin e → K) ≃L[K] (Fin d → K))
    (hd : HasStrictFDerivAt (fun x => M (f x)) (c.differential.comp L.toContinuousLinearMap) 0) :
    ∃ a : Chart S M e, a.param = f ∧ a.gram.det ≠ 0 ∧
      a.differential = c.differential.comp L.toContinuousLinearMap := by
  obtain rfl := dimension_eq L
  obtain ⟨r,hr,ho⟩ := c.open_of_differential hc hf h0 L hd
  let a : Chart S M e := {
    param := f
    origin := h0
    radius := r
    positive := hr
    chart := ho
    deriv := fun i j => (c.deriv i j).comp L.toContinuousLinearMap
    strict := by
      intro i j
      let P : Matrix (Fin n) (Fin n) K →L[K] K :=
        (show Matrix (Fin n) (Fin n) K →ₗ[K] K from
          { toFun := fun m => m i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        ).toContinuousLinearMap
      exact P.hasStrictFDerivAt.comp 0 hd }
  have ha : a.differential = c.differential.comp L.toContinuousLinearMap := rfl
  refine ⟨a, rfl, ?_, ha⟩
  have ht : a.tangent = combine c.tangent (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap) := by
    funext i
    rw [← a.differential_single, ha, ContinuousLinearMap.comp_apply, c.differential_eq_sum]
    rfl
  rw [← a.gramOf_tangent, ht, c.gramOf_det_linear]
  exact mul_ne_zero (pow_ne_zero _ (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero) hc

end Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart
