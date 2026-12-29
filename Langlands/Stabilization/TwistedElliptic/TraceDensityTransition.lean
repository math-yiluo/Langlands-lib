import Langlands.Stabilization.TwistedElliptic.TraceDensityChartProduct

/-! # Strict transitions between trace density charts -/

noncomputable section

open Topology Filter Metric
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart

variable {B K : Type*} [Group B] [TopologicalSpace B] [NontriviallyNormedField K]
  {n m d e : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
  {N : B → Matrix (Fin m) (Fin m) K} (c : Chart S M d) (a : Chart S N e)

/-- The linear map `L` is the strict differential at zero of a change of
parameters from `c` to `a` on the same subgroup. -/
def Transition (L : (Fin d → K) →L[K] (Fin e → K)) : Prop :=
  ∃ φ : (Fin d → K) → (Fin e → K), φ 0 = 0 ∧ HasStrictFDerivAt φ L 0 ∧
    ∀ᶠ x in 𝓝 0, c.param x = a.param (φ x)

variable {c a}

theorem Transition.leftInverse {L : (Fin d → K) →L[K] (Fin e → K)}
    {J : (Fin e → K) →L[K] (Fin d → K)} (h : c.Transition a L) (k : a.Transition c J) :
    Function.LeftInverse J L := by
  obtain ⟨φ, hφ0, hφ, he⟩ := h
  obtain ⟨ψ, hψ0, hψ, hf⟩ := k
  have ht := hφ.continuousAt
  rw [ContinuousAt, hφ0] at ht
  have hd := (hφ0.symm ▸ hψ : HasStrictFDerivAt ψ J (φ 0)).comp 0 hφ
  have ht' := hd.continuousAt
  rw [ContinuousAt, hφ0, hψ0] at ht'
  have hball := ball_mem_nhds (0 : Fin d → K) c.positive
  have hi : ψ ∘ φ =ᶠ[𝓝 0] id := by
    filter_upwards [he, ht.eventually hf, hball, ht' hball] with x hx hy hz hw
    exact c.injOn_param hw hz (hx.trans hy).symm
  have hder := (hd.congr_of_eventuallyEq hi).hasFDerivAt.unique (hasFDerivAt_id _)
  exact fun x => DFunLike.congr_fun hder x

variable [CompleteSpace K] (c a)

theorem transition_of_strict (ha : a.gram.det ≠ 0)
    {D : (Fin d → K) →L[K] Matrix (Fin m) (Fin m) K}
    (hd : HasStrictFDerivAt (fun x => N (c.param x)) D 0) :
    ∃ L, c.Transition a L := by
  obtain ⟨g, P, hg, _, hi⟩ := a.exists_retraction ha
  have ht := c.continuousAt_param
  rw [ContinuousAt, c.origin] at ht
  have h0 : g (N 1) = 0 := by simpa [a.origin] using hi.self_of_nhds
  have hg' : HasStrictFDerivAt g P (N (c.param 0)) := by simpa [c.origin] using hg
  refine ⟨P.comp D, fun x => g (N (c.param x)), by simpa [c.origin] using h0, hg'.comp 0 hd, ?_⟩
  filter_upwards [ht (a.image_mem_nhds hi)] with x hx
  obtain ⟨y, hy, hy'⟩ := hx
  change a.param y = c.param x at hy'
  change g (N (a.param y)) = y at hy
  rw [← hy', hy]

theorem exists_transition (hc : c.gram.det ≠ 0) (ha : a.gram.det ≠ 0)
    {D : (Fin d → K) →L[K] Matrix (Fin m) (Fin m) K}
    {D' : (Fin e → K) →L[K] Matrix (Fin n) (Fin n) K}
    (hd : HasStrictFDerivAt (fun x => N (c.param x)) D 0)
    (hd' : HasStrictFDerivAt (fun x => M (a.param x)) D' 0) :
    ∃ L : (Fin d → K) ≃L[K] (Fin e → K),
      c.Transition a L.toContinuousLinearMap ∧ a.Transition c L.symm.toContinuousLinearMap := by
  obtain ⟨L, hL⟩ := c.transition_of_strict a ha hd
  obtain ⟨J, hJ⟩ := a.transition_of_strict c hc hd'
  exact ⟨ContinuousLinearEquiv.equivOfInverse L J (hL.leftInverse hJ) (hJ.leftInverse hL), hL, hJ⟩

variable {c a}

theorem Transition.strict {L : (Fin d → K) →L[K] (Fin e → K)} (h : c.Transition a L) :
    HasStrictFDerivAt (fun x => N (c.param x)) (a.differential.comp L) 0 := by
  obtain ⟨φ, h0, hd, he⟩ := h
  have hs : HasStrictFDerivAt (fun x => N (a.param x)) a.differential (φ 0) := by
    rw [h0]
    exact a.differential_strict
  apply (hs.comp 0 hd).congr_of_eventuallyEq
  filter_upwards [he] with x hx
  simp only [hx]

theorem Transition.differential_eq {b : Chart S M e}
    {L : (Fin d → K) →L[K] (Fin e → K)} (h : c.Transition b L) :
    c.differential = b.differential.comp L :=
  c.differential_strict.hasFDerivAt.unique h.strict.hasFDerivAt

theorem exists_transition_same {b : Chart S M e} (hc : c.gram.det ≠ 0) (hb : b.gram.det ≠ 0) :
    ∃ L : (Fin d → K) ≃L[K] (Fin e → K),
      c.Transition b L.toContinuousLinearMap ∧ b.Transition c L.symm.toContinuousLinearMap :=
  c.exists_transition b hc hb c.differential_strict b.differential_strict

end Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart
