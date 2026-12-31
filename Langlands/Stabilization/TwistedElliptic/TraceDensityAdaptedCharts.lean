import Langlands.Stabilization.TwistedElliptic.TraceDensityAdaptedBasis
import Langlands.Stabilization.TwistedElliptic.TraceDensityReparametrization

/-! # Product parameters for the source of a quotient and its image -/

noncomputable section

open Metric Filter Topology
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {B C D K : Type*} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  [Group D] [NontriviallyNormedField K] {k d e n m : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}

private theorem slice_of_split (i : D →* B) (p : B →* C) (hi : Function.Injective i)
    (hker : ∀ t, p (i t) = 1) (c : Chart S M (k+d)) (a : Chart T N d)
    (z : (Fin k → K) → D) (f : (Fin d → K) → B)
    (hc : ∀ v, (c.param v).val = i (z (splitParameters K k d v).1) * f (splitParameters K k d v).2)
    (ha : ∀ v, (a.param v).val = p (f v)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSlice i p (Subtype.val '' (c.param '' ball 0 r))
      (Subtype.val '' (a.param '' ball 0 r)) (z '' ball 0 r) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds a.positive).filter_mono nhdsWithin_le_nhds] with r hr hr'
  have hr₀ : 0 < r := hr
  have hU : Subtype.val '' (c.param '' ball 0 r) =
      {x | ∃ u ∈ ball 0 r, ∃ t ∈ z '' ball 0 r, x = i t * f u} := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨h₁,h₂⟩ := (splitParameters_ball hr₀ v).mp hv
      exact ⟨_,h₂,_,⟨_,h₁,rfl⟩,hc v⟩
    · rintro ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩
      refine ⟨(splitParameters K k d).symm (v,u), ?_, ?_⟩
      · rw [splitParameters_ball hr₀, LinearEquiv.apply_symm_apply]
        exact ⟨hv,hu⟩
      · simp only [hc, LinearEquiv.apply_symm_apply]
  have hV : Subtype.val '' (a.param '' ball 0 r) = (p ∘ f) '' ball 0 r := by
    rw [Set.image_image]
    exact congrArg (fun g => g '' ball 0 r) (funext ha)
  rw [hU,hV]
  apply hasSlice_param _ _ _ _ _ hi hker
  intro v hv w hw h
  apply a.injOn_param (ball_subset_ball hr'.le hv) (ball_subset_ball hr'.le hw)
  exact Subtype.ext ((ha v).trans (h.trans (ha w).symm))

variable [CompleteSpace K] [IsTopologicalGroup B]

/-- Reparametrize both charts using the lifts from the first chart. The kernel
parameters then give the exact same fibre slice over each point of the second. -/
theorem adaptedCharts (i : D →* B) (p : B →* C) (hi : Function.Injective i)
    (hker : ∀ t, p (i t) = 1) (g : S →ₜ* T) (hg : ∀ s, (g s).val = p s.val)
    (z : (Fin k → K) → D) (f : (Fin k → K) → S) (hf : ∀ v, (f v).val = i (z v))
    (h₀ : f 0 = 1) (hcont : ContinuousAt f 0)
    (c : Chart S M e) (a : Chart T N d) (hc : c.gram.det ≠ 0) (ha : a.gram.det ≠ 0)
    (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (L : ((Fin k → K) × (Fin d → K)) ≃ₗ[K] (Fin e → K))
    (hd : ∃ A : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K, HasStrictFDerivAt (fun v => M (f v).val) A 0 ∧
      ∀ v, A v = c.differential (L (v,0)))
    (hp : ∃ A : (Fin e → K) →L[K] Matrix (Fin m) (Fin m) K, HasStrictFDerivAt (fun v => N (g (c.param v)).val) A 0 ∧
      ∀ v, A (L (0,v)) = a.differential v) :
    ∃ (u : Chart S M (k+d)) (v : Chart T N d), u.gram.det ≠ 0 ∧ v.gram.det ≠ 0 ∧
      (∀ x, u.differential x = c.differential (L (splitParameters K k d x))) ∧
      (∀ x, v.differential x = a.differential x) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), HasSlice i p (Subtype.val '' (u.param '' ball 0 r))
        (Subtype.val '' (v.param '' ball 0 r)) (z '' ball 0 r) := by
  obtain ⟨A,hA,hA'⟩ := hd
  obtain ⟨P,hP,hP'⟩ := hp
  let U := Fin k → K
  let V := Fin d → K
  let W := Fin (k+d) → K
  let l := L.toContinuousLinearEquiv
  let s := (splitParameters K k d).toContinuousLinearEquiv
  let q := (ContinuousLinearMap.fst K U V).comp s.toContinuousLinearMap
  let t := (ContinuousLinearMap.snd K U V).comp s.toContinuousLinearMap
  let b := l.toContinuousLinearMap.comp (ContinuousLinearMap.inr K U V)
  let y (x : V) := c.param (b x)
  have hy : ContinuousAt y 0 := by
    apply ContinuousAt.comp _ (b.continuous.continuousAt)
    rw [map_zero]
    exact c.continuousAt_param
  have hy₀ : y 0 = 1 := by simp [y, c.origin]
  have dv : HasStrictFDerivAt (fun x => N (g (y x)).val) a.differential 0 := by
    have eq : a.differential = P.comp b := ContinuousLinearMap.ext fun v => (hP' v).symm
    rw [eq]
    have h : HasStrictFDerivAt (fun v => N (g (c.param v)).val) P (b 0) := by
      rw [map_zero]
      exact hP
    exact h.comp 0 b.hasStrictFDerivAt
  obtain ⟨v,hv,hvg,hvd⟩ := a.reparametrize ha (f := fun x => g (y x))
    (g.continuous.continuousAt.comp hy) (by rw [hy₀, map_one])
    (ContinuousLinearEquiv.refl K V) dv
  let F (x : W) := f (q x) * y (t x)
  have hF : ContinuousAt F 0 := by
    apply ContinuousAt.mul
    · exact ContinuousAt.comp (by rw [map_zero]; exact hcont) q.continuous.continuousAt
    · exact (show ContinuousAt y (t 0) by rw [map_zero]; exact hy).comp t.continuous.continuousAt
  have hF₀ : F 0 = 1 := by simp [F, h₀, hy₀]
  have hq : HasStrictFDerivAt (fun x => M (f (q x)).val) (A.comp q) 0 := by
    have h : HasStrictFDerivAt (fun v => M (f v).val) A (q 0) := by
      rw [map_zero]
      exact hA
    exact h.comp 0 q.hasStrictFDerivAt
  have ht : HasStrictFDerivAt (fun x => M (y (t x)).val) (c.differential.comp (b.comp t)) 0 := by
    have h : HasStrictFDerivAt (fun v => M (c.param v).val) c.differential ((b.comp t) 0) := by
      rw [map_zero]
      exact c.differential_strict
    exact h.comp 0 (b.comp t).hasStrictFDerivAt
  have du : HasStrictFDerivAt (fun x => M (F x).val)
      (c.differential.comp (s.trans l).toContinuousLinearMap) 0 := by
    simp only [F, Subgroup.coe_mul, hm]
    convert! hq.mul' ht using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [h₀, hy₀, h1]
    change c.differential (L (s x)) = 1 * c.differential (L (0,(s x).2)) +
      A (q x) * 1
    rw [mul_one, one_mul, hA', ← map_add, ← map_add]
    change c.differential (L (s x)) = c.differential (L ((0,(s x).2) + ((s x).1,0)))
    simp
  obtain ⟨u,hu,hug,hud⟩ := c.reparametrize hc hF hF₀ (s.trans l) du
  refine ⟨u,v,hug,hvg,fun x => ?_,fun x => ?_,?_⟩
  · rw [hud]; rfl
  · rw [hvd]; rfl
  · apply slice_of_split i p hi hker u v z (fun x => (y x).val)
    · intro x
      rw [hu]
      exact congrArg (fun a => a * (y (t x)).val) (hf (q x))
    · intro x
      rw [hv]
      exact hg _

end Langlands.Stabilization.TwistedElliptic.TraceDensity
