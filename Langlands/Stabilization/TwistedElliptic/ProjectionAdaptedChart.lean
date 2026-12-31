import Langlands.Stabilization.TwistedElliptic.ProjectionChartSlice

/-! # Trace charts adapted to a kernel parametrization -/

noncomputable section

open Topology Filter Metric
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart

variable {K B : Type*} [NontriviallyNormedField K] [Group B] [TopologicalSpace B]
  {k d r n m : ℕ} {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K}
  {N : B → Matrix (Fin m) (Fin m) K}

/-- Product parameters and a strictly differentiable transition to the
original parameters. The first variables run in the specified family. -/
structure Adaptation (c : Chart S M r) (g : (Fin k → K) → S) (d : ℕ) where
  transverse : (Fin d → K) →L[K] (Fin r → K)
  coord : (Fin (k + d) → K) ≃L[K] (Fin r → K)
  change : (Fin (k + d) → K) → (Fin r → K)
  origin : change 0 = 0
  strict : HasStrictFDerivAt change (coord : _ →L[K] _) 0
  product : ∀ᶠ v in 𝓝 (0 : Fin (k + d) → K), c.param (change v) =
    g (splitParameters K k d v).1 * c.param (transverse (splitParameters K k d v).2)

variable {c : Chart S M r} {g : (Fin k → K) → S}

namespace Adaptation

variable (a : c.Adaptation g d)

/-- The lift obtained by setting the kernel coordinate to zero. -/
def lift (v : Fin d → K) : S := c.param (a.transverse v)

/-- Complete product coordinates, defined even outside the chart domain. -/
def param (v : Fin (k + d) → K) : S :=
  g (splitParameters K k d v).1 * a.lift (splitParameters K k d v).2

include a in
theorem dim : k + d = r := by
  simpa using a.coord.toLinearEquiv.finrank_eq

theorem param_zero : a.param 0 = 1 := by
  exact a.product.self_of_nhds.symm.trans (by rw [a.origin, c.origin])

theorem lift_zero : a.lift 0 = 1 := by simp [lift, c.origin]

theorem open_param [CompleteSpace K] : ∃ s : ℝ, 0 < s ∧
    IsOpenEmbedding (fun v : ball (0 : Fin (k + d) → K) s => a.param v.val) := by
  let e := a.strict.toOpenPartialHomeomorph a.change
  have hs : e.source ∈ 𝓝 0 := e.open_source.mem_nhds a.strict.mem_toOpenPartialHomeomorph_source
  have ht := a.strict.continuousAt
  rw [ContinuousAt, a.origin] at ht
  obtain ⟨s, hs', hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (inter_mem (ht (ball_mem_nhds _ c.positive)) a.product))
  have ho : IsOpenEmbedding (fun v : ball (0 : Fin (k + d) → K) s => a.change v.val) :=
    e.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion
      (fun _ hv => (hsub hv).1) (isOpen_ball.preimage continuous_subtype_val))
  let f : ball (0 : Fin (k + d) → K) s → ball (0 : Fin r → K) c.radius :=
    fun v => ⟨a.change v.val, (hsub v.property).2.1⟩
  have hf : IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (ho.continuous.subtype_mk _) (fun _ _ h => ho.injective (congrArg Subtype.val h))
    (ho.isOpenMap.subtype_mk _)
  refine ⟨s, hs', ?_⟩
  have he : (fun v : ball (0 : Fin (k + d) → K) s => a.param v.val) =
      (fun v : ball (0 : Fin r → K) c.radius => c.param v.val) ∘ f :=
    funext fun v => (hsub v.property).2.2.symm
  rw [he]
  exact c.chart.comp hf

theorem exists_chart [CompleteSpace K] (b : Chart S N r) (h : b.param = c.param) :
    ∃ t : Chart S N (k + d), t.param = a.param ∧
      ∀ v, t.differential v = b.differential (a.coord v) := by
  obtain ⟨s, hs, ho⟩ := a.open_param
  let t : Chart S N (k + d) := {
    param := a.param
    origin := a.param_zero
    radius := s
    positive := hs
    chart := ho
    deriv := fun i j => (b.deriv i j).comp a.coord.toContinuousLinearMap
    strict := by
      intro i j
      have hd := b.strict i j
      rw [← a.origin] at hd
      apply (hd.comp 0 a.strict).congr_of_eventuallyEq
      filter_upwards [a.product] with v hv
      simp only [h, hv]
      rfl }
  exact ⟨t, rfl, fun v => rfl⟩

end Adaptation

private theorem extend_injection [CompleteSpace K]
    (L : (Fin k → K) →L[K] (Fin r → K)) (hi : Function.Injective L) :
    ∃ (d : ℕ) (e : ((Fin k → K) × (Fin d → K)) ≃L[K] (Fin r → K)),
      ∀ v, e (v, 0) = L v := by
  let U := LinearMap.range L.toLinearMap
  obtain ⟨V, hV⟩ := U.exists_isCompl
  let d := Module.finrank K V
  let a := LinearEquiv.ofInjective L.toLinearMap hi
  let b : (Fin d → K) ≃ₗ[K] V := (Module.finBasis K V).equivFun.symm
  let e := (a.prodCongr b).trans (Submodule.prodEquivOfIsCompl U V hV)
  refine ⟨d, e.toContinuousLinearEquiv, fun v => ?_⟩
  change (a v).val + (b 0).val = L v
  rw [map_zero, Submodule.coe_zero, add_zero]
  rfl

variable [CompleteSpace K]

/-- Express a matrix-differentiable family in chart coordinates. -/
theorem kernel_coordinates (c : Chart S M r) (hc : c.gram.det ≠ 0)
    (hg : g 0 = 1) (ht : ContinuousAt g 0)
    {D : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K}
    (hd : HasStrictFDerivAt (fun v => M (g v).val) D 0) :
    ∃ (u : (Fin k → K) → (Fin r → K)) (L : (Fin k → K) →L[K] (Fin r → K)),
      u 0 = 0 ∧ HasStrictFDerivAt u L 0 ∧ (∀ᶠ v in 𝓝 0, c.param (u v) = g v) ∧
      ∀ v, c.differential (L v) = D v := by
  obtain ⟨l, P, hl, _, hi⟩ := c.exists_retraction hc
  have hl' : HasStrictFDerivAt l P (M (g 0).val) := by simpa [hg] using hl
  let u := fun v => l (M (g v).val)
  have h0 : u 0 = 0 := by simpa [u, hg, c.origin] using hi.self_of_nhds
  have hu : HasStrictFDerivAt u (P.comp D) 0 := hl'.comp 0 hd
  have he : ∀ᶠ v in 𝓝 0, c.param (u v) = g v := by
    rw [ContinuousAt, hg] at ht
    filter_upwards [ht (c.image_mem_nhds hi)] with v hv
    obtain ⟨w, hw, hw'⟩ := hv
    change l (M (c.param w).val) = w at hw
    dsimp [u]
    rw [← hw', hw]
  refine ⟨u, P.comp D, h0, hu, he, ?_⟩
  have hc' := c.differential_strict
  rw [← h0] at hc'
  have hEq : (fun v => M (g v).val) =ᶠ[𝓝 0] (fun v => M (c.param v).val) ∘ u := by
    filter_upwards [he] with v hv
    simp only [Function.comp_apply, hv]
  exact fun v => DFunLike.congr_fun (((hc'.comp 0 hu).congr_of_eventuallyEq hEq.symm).hasFDerivAt.unique
    hd.hasFDerivAt) v

variable [IsTopologicalGroup B]

/-- An injective kernel differential can be completed to product coordinates.
The transition is built using strict differentiability of multiplication. -/
theorem exists_adaptation (c : Chart S M r) (hc : c.gram.det ≠ 0)
    (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hg : g 0 = 1) (ht : ContinuousAt g 0)
    {D : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K}
    (hd : HasStrictFDerivAt (fun v => M (g v).val) D 0) (hi : Function.Injective D) :
    ∃ d, Nonempty (c.Adaptation g d) := by
  obtain ⟨u, L, h0, hu, he, hL⟩ := c.kernel_coordinates hc hg ht hd
  have hLi : Function.Injective L := by
    intro x y h
    apply hi
    rw [← hL, ← hL, h]
  obtain ⟨d, e, h₁⟩ := extend_injection L hLi
  let s := (splitParameters K k d).toContinuousLinearEquiv
  let a := (ContinuousLinearMap.fst K (Fin k → K) (Fin d → K)).comp s.toContinuousLinearMap
  let b := (ContinuousLinearMap.snd K (Fin k → K) (Fin d → K)).comp s.toContinuousLinearMap
  let t := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr K (Fin k → K) (Fin d → K))
  obtain ⟨_, _, _, _, p, hp0, hp, hmul⟩ := c.hasStrictProduct hc h1 hm
  have hu' : HasStrictFDerivAt u L (a 0) := by rw [map_zero]; exact hu
  let z := fun v => (u (a v), t (b v))
  have hz : HasStrictFDerivAt z ((L.comp a).prod (t.comp b)) 0 :=
    (hu'.comp 0 a.hasStrictFDerivAt).prodMk (t.comp b).hasStrictFDerivAt
  have hz0 : z 0 = (0, 0) := by simp [z, h0]
  rw [← hz0] at hp
  refine ⟨d, ⟨t, s.trans e, p ∘ z, by rw [Function.comp_apply, hz0, hp0], ?_, ?_⟩⟩
  · convert! hp.comp 0 hz using 1
    apply ContinuousLinearMap.ext
    intro v
    change e (s v) = L (s v).1 + e (0, (s v).2)
    rw [← h₁, ← map_add]
    simp
  · have ha := a.continuous.continuousAt (x := 0)
    rw [ContinuousAt, map_zero] at ha
    have hf := hz.continuousAt
    rw [ContinuousAt, hz0] at hf
    filter_upwards [hf.eventually hmul, ha.eventually he] with v hv hw
    exact hv.trans (congrArg (fun x => x * c.param (t (b v))) hw)

end Langlands.Stabilization.TwistedElliptic.TraceDensity.Chart
