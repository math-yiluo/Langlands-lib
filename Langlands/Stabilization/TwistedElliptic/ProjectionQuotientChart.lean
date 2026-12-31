import Langlands.Stabilization.TwistedElliptic.ProjectionAdaptedChart

/-! # Quotient charts in the transverse variables -/

noncomputable section

open Topology Filter Metric
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {K B C H : Type*} [NontriviallyNormedField K] [Group B] [TopologicalSpace B]
  [Group C] [TopologicalSpace C] [Group H] [TopologicalSpace H]
  {k d n m : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}

/-- A parametrization of the kernel of an open map near the identity. -/
structure KernelParameters (q : S →* T) (g : (Fin k → K) → S) : Prop where
  continuous : Continuous q
  openMap : IsOpenMap q
  origin : g 0 = 1
  kernel : ∀ v, q (g v) = 1
  localRange : ∀ r : ℝ, 0 < r → ∀ᶠ x in 𝓝 (1 : S), q x = 1 → x ∈ g '' ball 0 r

theorem kernelParameters_of_embedding {q : S →* T} (hq : Continuous q) (ho : IsOpenMap q)
    (i : H →* S) (hi : IsEmbedding i) (hex : i.range = q.ker) (u : (Fin k → K) → H)
    (hu : u 0 = 1) (hn : ∀ r : ℝ, 0 < r → u '' ball 0 r ∈ 𝓝 1) :
    KernelParameters q (fun v => i (u v)) := by
  refine ⟨hq, ho, by rw [hu, map_one], fun v => MonoidHom.mem_ker.mp ?_, ?_⟩
  · rw [← hex]; exact ⟨u v, rfl⟩
  intro r hr
  have h := hn r hr
  rw [hi.isInducing.nhds_eq_comap, map_one] at h
  obtain ⟨U, hU, hsub⟩ := h
  filter_upwards [hU] with x hx hqx
  obtain ⟨y, rfl⟩ := (show x ∈ i.range by rw [hex]; exact hqx)
  obtain ⟨v, hv, rfl⟩ := hsub (show y ∈ i ⁻¹' U from hx)
  exact ⟨v, hv, rfl⟩

namespace Chart

variable [CompleteSpace K] (c : Chart S M (k + d)) {q : S →* T} {g : (Fin k → K) → S}
  {l : (Fin d → K) → S}

/-- Tangents along the first coordinate block can be read from the restriction
of the matrix map to the kernel parameters. -/
theorem kernel_tangent {D : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K}
    (hd : HasStrictFDerivAt
      (fun w => M (c.param ((splitParameters K k d).symm (w, 0))).val) D 0) (i : Fin k) :
    c.tangent (finSumFinEquiv (Sum.inl i)) = D (Pi.single i 1) := by
  let L := (splitParameters K k d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl K (Fin k → K) (Fin d → K))
  have h : HasStrictFDerivAt (fun v => M (c.param v).val) c.differential (L 0) := by
    rw [map_zero]; exact c.differential_strict
  have he : c.differential.comp L = D := (h.comp 0 L.hasStrictFDerivAt).hasFDerivAt.unique hd.hasFDerivAt
  have hi : L (Pi.single i 1) = Pi.single (finSumFinEquiv (Sum.inl i)) 1 :=
    (splitParameters K k d).symm_apply_eq.mpr (splitParameters_inl i).symm
  rw [← he, ContinuousLinearMap.comp_apply, hi, differential_single]

variable [IsTopologicalGroup B]

private theorem transverse_embedding (h : KernelParameters q g) (hl : l 0 = 1)
    (hc : ∀ v, c.param v = g (splitParameters K k d v).1 * l (splitParameters K k d v).2) :
    ∃ s : ℝ, 0 < s ∧ IsOpenEmbedding
      (fun x : ball (0 : Fin d → K) s => q (l x.val)) := by
  let e := (splitParameters K k d).toContinuousLinearEquiv
  have hparam (a : Fin k → K) (v : Fin d → K) :
      c.param (e.symm (a, v)) = g a * l v := by
    change c.param ((splitParameters K k d).symm _) = _
    rw [hc, LinearEquiv.apply_symm_apply]
  have hball {a : Fin k → K} {v : Fin d → K} (ha : a ∈ ball 0 c.radius)
      (hv : v ∈ ball 0 c.radius) : e.symm (a, v) ∈ ball 0 c.radius := by
    change (splitParameters K k d).symm _ ∈ _
    rw [splitParameters_ball c.positive, LinearEquiv.apply_symm_apply]
    exact ⟨ha, hv⟩
  have hlc : ContinuousOn l (ball 0 c.radius) := by
    have hEq : l = fun v => c.param (e.symm (0, v)) := by
      funext v
      rw [hparam, h.origin, one_mul]
    rw [hEq]
    exact c.continuousOn_param.comp (by fun_prop) (fun _ hv => hball (mem_ball_self c.positive) hv)
  have hl0 := hlc.continuousAt (ball_mem_nhds _ c.positive)
  have ht : Tendsto (fun z : (Fin d → K) × (Fin d → K) => l z.1 * (l z.2)⁻¹)
      (𝓝 (0, 0)) (𝓝 1) := by
    have hcomp : ContinuousAt (fun z : (Fin d → K) × (Fin d → K) => l z.1 * (l z.2)⁻¹) (0, 0) :=
      (hl0.comp (f := Prod.fst) continuousAt_fst).mul (hl0.comp (f := Prod.snd) continuousAt_snd).inv
    simpa [ContinuousAt, hl] using hcomp
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp (ht.eventually (h.localRange c.radius c.positive))
  let t := min s c.radius
  have ht₀ : 0 < t := lt_min hs c.positive
  have hsub : ball (0 : Fin d → K) t ⊆ ball 0 c.radius := ball_subset_ball (min_le_right _ _)
  refine ⟨t, ht₀, .of_continuous_injective_isOpenMap
    (h.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (hlc.mono hsub))) ?_ ?_⟩
  · intro v w hEq
    have hp : (v.val, w.val) ∈ ball (0, 0) s := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) v.property, ball_subset_ball (min_le_left _ _) w.property⟩
    have hker : q (l v.val * (l w.val)⁻¹) = 1 := by
      change q (l v.val) = q (l w.val) at hEq
      rw [map_mul, map_inv, hEq, mul_inv_cancel]
    obtain ⟨a, ha, he⟩ := hs' hp hker
    change g a = l v.val * (l w.val)⁻¹ at he
    have heq : c.param (e.symm (0, v.val)) = c.param (e.symm (a, w.val)) := by
      rw [hparam, hparam, he, inv_mul_cancel_right, h.origin, one_mul]
    have hE := c.injOn_param (hball (mem_ball_self c.positive) (hsub v.property))
      (hball ha (hsub w.property)) heq
    exact Subtype.ext (congrArg Prod.snd (e.symm.injective hE))
  · intro U hU
    let A := ball (0 : Fin k → K) t ×ˢ (Subtype.val '' U)
    have hA : IsOpen A := isOpen_ball.prod (isOpen_ball.isOpenMap_subtype_val U hU)
    have hA' : IsOpen (e ⁻¹' A) := hA.preimage e.continuous
    have hinc : e ⁻¹' A ⊆ ball 0 c.radius := by
      rintro v ⟨hv, w, _, hw⟩
      apply ball_subset_ball (min_le_right s c.radius)
      rw [splitParameters_ball ht₀]
      change (e v).1 ∈ ball 0 t ∧ (e v).2 ∈ ball 0 t
      exact ⟨hv, hw ▸ w.property⟩
    have he : (fun x : ball (0 : Fin d → K) t => q (l x.val)) '' U =
        q '' (c.param '' (e ⁻¹' A)) := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨_, ⟨e.symm (0, v.val), ?_, rfl⟩, ?_⟩
        · rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
          exact ⟨mem_ball_self ht₀, v, hv, rfl⟩
        · rw [hparam, h.origin, one_mul]
      · rintro ⟨_, ⟨v, ⟨_, w, hw, hw'⟩, rfl⟩, rfl⟩
        refine ⟨w, hw, ?_⟩
        rw [hc, map_mul, h.kernel, one_mul]
        exact congrArg (fun z => q (l z)) hw'
    rw [he]
    apply h.openMap
    have ho := c.chart.isOpenMap (Subtype.val ⁻¹' (e ⁻¹' A)) (hA'.preimage continuous_subtype_val)
    convert ho using 1
    ext x
    exact ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hinc hv⟩, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v.val, hv, h⟩⟩

/-- Project a chart for a pulled-back matrix map. The new chart has exactly
the transverse tangents of the pullback, whose kernel tangents vanish. -/
theorem exists_quotient (h : KernelParameters q g) (hl : l 0 = 1)
    (hc : ∀ v, c.param v = g (splitParameters K k d v).1 * l (splitParameters K k d v).2)
    (hN : ∀ x : S, M x.val = N (q x).val) :
    ∃ b : Chart T N d, b.param = q ∘ l ∧
      (∀ v, c.differential v = b.differential (splitParameters K k d v).2) ∧
      (∀ i : Fin k, c.tangent (finSumFinEquiv (Sum.inl i)) = 0) ∧
      (∀ i : Fin d, c.tangent (finSumFinEquiv (Sum.inr i)) = b.tangent i) := by
  obtain ⟨s, hs, ho⟩ := c.transverse_embedding h hl hc
  let L := (splitParameters K k d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr K (Fin k → K) (Fin d → K))
  have hp (v) : M (c.param v).val = N (q (l (splitParameters K k d v).2)).val := by
    rw [hN, hc, map_mul, h.kernel, one_mul]
  let b : Chart T N d := {
    param := q ∘ l
    origin := by rw [Function.comp_apply, hl, map_one]
    radius := s
    positive := hs
    chart := ho
    deriv := fun i j => (c.deriv i j).comp L
    strict := by
      intro i j
      have hd := c.strict i j
      rw [← (map_zero L)] at hd
      apply (hd.comp 0 L.hasStrictFDerivAt).congr_of_eventuallyEq
      exact Eventually.of_forall fun v => by
        change M (c.param ((splitParameters K k d).symm (0, v))).val i j = N (q (l v)).val i j
        rw [hp, LinearEquiv.apply_symm_apply] }
  let P := (ContinuousLinearMap.snd K (Fin k → K) (Fin d → K)).comp
    (splitParameters K k d).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := b.differential_strict
  rw [← map_zero P] at hd
  have he : HasStrictFDerivAt (fun v => M (c.param v).val) (b.differential.comp P) 0 := by
    apply (hd.comp 0 P.hasStrictFDerivAt).congr_of_eventuallyEq
    exact Eventually.of_forall fun v => (hp v).symm
  have hD (v) : c.differential v = b.differential (splitParameters K k d v).2 :=
    DFunLike.congr_fun (c.differential_strict.hasFDerivAt.unique he.hasFDerivAt) v
  refine ⟨b, rfl, hD, fun i => ?_, fun i => ?_⟩
  · rw [← differential_single, hD, splitParameters_inl]
    exact map_zero _
  · rw [← differential_single, hD, splitParameters_inr]
    rfl

end Chart
end Langlands.Stabilization.TwistedElliptic.TraceDensity
