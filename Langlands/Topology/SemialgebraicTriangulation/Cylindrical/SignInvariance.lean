import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.OverBase

/-! # Constant signs of a factor on the graphs and bands of the root sections -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial

/-- Two finite families of reals, the first strictly below the second, are separated by a real
number. -/
lemma exists_between_finset {ι : Type*} (A B : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ B, f i < f j) :
    ∃ s, (∀ i ∈ A, f i < s) ∧ (∀ j ∈ B, s < f j) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j0, _, hj⟩ := B.exists_min_image f hB
      exact ⟨f j0 - 1, by simp, fun j hj' => by linarith [hj j hj']⟩
  · obtain ⟨i0, hi0, hi⟩ := A.exists_max_image f hA
    rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨f i0 + 1, fun i hi' => by linarith [hi i hi'], by simp⟩
    · obtain ⟨j0, hj0, hj⟩ := B.exists_min_image f hB
      have := h i0 hi0 j0 hj0
      exact ⟨(f i0 + f j0) / 2, fun i hi' => by linarith [hi i hi'],
        fun j hj' => by linarith [hj j hj']⟩

/-- A function tending to a nonzero limit eventually has the sign of the limit. -/
lemma eventually_sign_eq {α : Type*} {l : Filter α} {g : α → ℝ} {v : ℝ}
    (hg : Tendsto g l (𝓝 v)) (hv : v ≠ 0) :
    ∀ᶠ x in l, SignType.sign (g x) = SignType.sign v := by
  rcases hv.lt_or_gt with hv | hv
  · filter_upwards [hg.eventually (eventually_lt_nhds hv)] with x hx
    rw [sign_neg hx, sign_neg hv]
  · filter_upwards [hg.eventually (eventually_gt_nhds hv)] with x hx
    rw [sign_pos hx, sign_pos hv]

lemma lt_iff_lt_of_sign_sub_eq {a b c d : ℝ}
    (h : SignType.sign (a - c) = SignType.sign (b - d)) : (a < c ↔ b < d) := by
  rw [← sub_neg, ← sub_neg (a := b), ← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h]

lemma gt_iff_gt_of_sign_sub_eq {a b c d : ℝ}
    (h : SignType.sign (a - c) = SignType.sign (b - d)) : (c < a ↔ d < b) := by
  rw [← sub_pos, ← sub_pos (a := b), ← sign_eq_one_iff, ← sign_eq_one_iff, h]

lemma eq_iff_eq_of_sign_sub_eq {a b c d : ℝ}
    (h : SignType.sign (a - c) = SignType.sign (b - d)) : (a = c ↔ b = d) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := b), ← sign_eq_zero_iff (a := a - c), h,
    sign_eq_zero_iff]

/-- Two nonzero reals with different signs bound an interval containing `0`. -/
lemma zero_mem_uIcc_of_sign_ne {u u' : ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : SignType.sign u ≠ SignType.sign u') : (0 : ℝ) ∈ Set.uIcc u u' := by
  rcases hu.lt_or_gt with hu | hu <;> rcases hu'.lt_or_gt with hu' | hu'
  · exact absurd (by rw [sign_neg hu, sign_neg hu']) h
  · exact Set.mem_uIcc.2 (Or.inl ⟨hu.le, hu'.le⟩)
  · exact Set.mem_uIcc.2 (Or.inr ⟨hu'.le, hu.le⟩)
  · exact absurd (by rw [sign_pos hu, sign_pos hu']) h

variable {n : ℕ} {F G : (MvPolynomial (Fin n) ℝ)[X]} {Z : Set (Fin n → ℝ)} {l : ℕ}
  {ξ : Fin l → (Fin n → ℝ) → ℝ}

/-- On one fibre, a factor of `F` has the same sign at two points that are not roots of `F` and
lie on the same side of every root of `F`. -/
lemma sign_eq_of_same_band (hGF : G ∣ F) {x : Fin n → ℝ}
    (hroots : ∀ t : ℝ, (spec x F).eval t = 0 ↔ ∃ j, ξ j x = t) {s s' : ℝ}
    (hs : ∀ j, s ≠ ξ j x) (h : ∀ j, SignType.sign (s - ξ j x) = SignType.sign (s' - ξ j x)) :
    SignType.sign ((spec x G).eval s) = SignType.sign ((spec x G).eval s') := by
  have hno : ∀ ρ ∈ Set.uIcc s s', (spec x G).eval ρ ≠ 0 := by
    intro ρ hρ hzero
    have hF : (spec x F).eval ρ = 0 :=
      eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hGF) hzero
    obtain ⟨j, rfl⟩ := (hroots ρ).1 hF
    have hlt := lt_iff_lt_of_sign_sub_eq (h j)
    have hgt := gt_iff_gt_of_sign_sub_eq (h j)
    rcases (hs j).lt_or_gt with h1 | h1
    · have h2 := hlt.1 h1
      rcases Set.mem_uIcc.1 hρ with ⟨_, h3⟩ | ⟨_, h3⟩ <;> linarith
    · have h2 := hgt.1 h1
      rcases Set.mem_uIcc.1 hρ with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
  by_contra hne
  have h0 := zero_mem_uIcc_of_sign_ne (hno s Set.left_mem_uIcc) (hno s' Set.right_mem_uIcc) hne
  obtain ⟨ρ, hρ, hρ0⟩ :=
    intermediate_value_uIcc (f := fun t => (spec x G).eval t)
      (Polynomial.continuous _).continuousOn h0
  exact hno ρ hρ hρ0

variable (hZ : IsPreconnected Z) (hcont : ∀ j, ContinuousOn (ξ j) Z)
  (hmono : ∀ x ∈ Z, StrictMono fun j => ξ j x)
  (hroots : ∀ x ∈ Z, ∀ t : ℝ, (spec x F).eval t = 0 ↔ ∃ j, ξ j x = t) (hGF : G ∣ F)
  (hzero : ∀ j, ∀ x0 ∈ Z, (spec x0 G).eval (ξ j x0) = 0 →
    ∀ᶠ x in 𝓝[Z] x0, (spec x G).eval (ξ j x) = 0)

include hZ hcont hzero in
/-- A factor of `F` has constant sign along the graph of each root section. -/
lemma sign_graph_eq (j : Fin l) {x y : Fin n → ℝ} (hx : x ∈ Z) (hy : y ∈ Z) :
    SignType.sign ((spec x G).eval (ξ j x)) = SignType.sign ((spec y G).eval (ξ j y)) := by
  refine eq_of_locally_eq hZ (f := fun x => SignType.sign ((spec x G).eval (ξ j x)))
    (fun x0 hx0 => ?_) hx hy
  by_cases h0 : (spec x0 G).eval (ξ j x0) = 0
  · exact (hzero j x0 hx0 h0).mono fun x hx => by simp only [hx, h0]
  · have hc : ContinuousWithinAt (fun x => (spec x G).eval (ξ j x)) Z x0 :=
      (continuous_eval_spec G).continuousAt.comp_continuousWithinAt
        ((hcont j x0 hx0).prodMk continuousWithinAt_id)
    exact eventually_sign_eq hc h0

include hmono in
/-- Every band realized over one point of `Z` is realized over every point of `Z`. -/
lemma exists_same_band {x : Fin n → ℝ} (hx : x ∈ Z) {s : ℝ} (hs : ∀ j, s ≠ ξ j x) {z : Fin n → ℝ}
    (hz : z ∈ Z) : ∃ s', ∀ j, SignType.sign (s' - ξ j z) = SignType.sign (s - ξ j x) := by
  classical
  obtain ⟨s', hA, hB⟩ := exists_between_finset (Finset.univ.filter fun j => ξ j x < s)
    (Finset.univ.filter fun j => s < ξ j x) (fun j => ξ j z) (by
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hmono z hz ((hmono x hx).lt_iff_lt.1 (hi.trans hj)))
  refine ⟨s', fun j => ?_⟩
  rcases (hs j).lt_or_gt with h | h
  · have := hB j (by simp [h])
    rw [sign_neg (sub_neg.2 this), sign_neg (sub_neg.2 h)]
  · have := hA j (by simp [h])
    rw [sign_pos (sub_pos.2 this), sign_pos (sub_pos.2 h)]

include hZ hcont hmono hroots hGF in
/-- A factor of `F` has constant sign on each band between consecutive root sections. -/
lemma sign_band_eq {x : Fin n → ℝ} (hx : x ∈ Z) {s : ℝ} (hs : ∀ j, s ≠ ξ j x)
    {y : Fin n → ℝ} (hy : y ∈ Z) {t : ℝ}
    (hst : ∀ j, SignType.sign (s - ξ j x) = SignType.sign (t - ξ j y)) :
    SignType.sign ((spec x G).eval s) = SignType.sign ((spec y G).eval t) := by
  classical
  set v : Fin l → SignType := fun j => SignType.sign (s - ξ j x) with hv
  have hv0 : ∀ j, v j ≠ 0 := fun j => by
    simp only [hv, ne_eq, sign_eq_zero_iff, sub_eq_zero]
    exact hs j
  let c : (Fin n → ℝ) → ℝ := fun z =>
    if h : ∃ s', ∀ j, SignType.sign (s' - ξ j z) = v j then h.choose else 0
  have hc : ∀ z ∈ Z, ∀ j, SignType.sign (c z - ξ j z) = v j := by
    intro z hz
    have h : ∃ s', ∀ j, SignType.sign (s' - ξ j z) = v j := exists_same_band hmono hx hs hz
    rw [show c z = h.choose from dite_eq_left h]
    exact h.choose_spec
  have hnot : ∀ z ∈ Z, ∀ s', (∀ j, SignType.sign (s' - ξ j z) = v j) → ∀ j, s' ≠ ξ j z := by
    intro z _ s' hs' j hj
    have := hs' j
    rw [hj, sub_self, sign_zero] at this
    exact hv0 j this.symm
  have key : ∀ z (hz : z ∈ Z) s', (∀ j, SignType.sign (s' - ξ j z) = v j) →
      SignType.sign ((spec z G).eval (c z)) = SignType.sign ((spec z G).eval s') := by
    intro z hz s' hs'
    exact sign_eq_of_same_band hGF (hroots z hz) (hnot z hz _ (hc z hz))
      (fun j => (hc z hz j).trans (hs' j).symm)
  have hloc : ∀ z0 ∈ Z, ∀ᶠ z in 𝓝[Z] z0,
      SignType.sign ((spec z G).eval (c z)) = SignType.sign ((spec z0 G).eval (c z0)) := by
    intro z0 hz0
    set s0 := c z0
    have hband : ∀ᶠ z in 𝓝[Z] z0, ∀ j, SignType.sign (s0 - ξ j z) = v j := by
      refine eventually_all.2 fun j => ?_
      have hne : s0 - ξ j z0 ≠ 0 := sub_ne_zero.2 (hnot z0 hz0 _ (hc z0 hz0) j)
      have hlim : Tendsto (fun z => s0 - ξ j z) (𝓝[Z] z0) (𝓝 (s0 - ξ j z0)) :=
        tendsto_const_nhds.sub (hcont j z0 hz0)
      exact (eventually_sign_eq hlim hne).mono fun z hz => hz.trans (hc z0 hz0 j)
    have hG0 : (spec z0 G).eval s0 ≠ 0 := by
      intro h0
      have hF : (spec z0 F).eval s0 = 0 :=
        eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hGF) h0
      obtain ⟨j, hj⟩ := (hroots z0 hz0 s0).1 hF
      exact hnot z0 hz0 _ (hc z0 hz0) j hj.symm
    have hlim : Tendsto (fun z => (spec z G).eval s0) (𝓝[Z] z0) (𝓝 ((spec z0 G).eval s0)) := by
      have : Continuous fun z : Fin n → ℝ => (spec z G).eval s0 :=
        (continuous_eval_spec G).comp (continuous_const.prodMk continuous_id)
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hband, eventually_sign_eq hlim hG0, self_mem_nhdsWithin] with z hz hzs hzZ
    rw [key z hzZ s0 hz, hzs]
  have hconst := eq_of_locally_eq hZ hloc hx hy
  rw [← key x hx s (fun j => rfl), ← key y hy t (fun j => (hst j).symm), hconst]

include hZ hcont hmono hroots hGF hzero in
/-- A factor of `F` has the same sign at two points of the cylinder over `Z` that lie on the same
side of every root section. -/
theorem sign_eq_of_sign_sub_eq {x y : Fin n → ℝ} (hx : x ∈ Z) (hy : y ∈ Z) {s t : ℝ}
    (hst : ∀ j, SignType.sign (s - ξ j x) = SignType.sign (t - ξ j y)) :
    SignType.sign ((spec x G).eval s) = SignType.sign ((spec y G).eval t) := by
  by_cases h : ∃ j, s = ξ j x
  · obtain ⟨j, rfl⟩ := h
    have ht : t = ξ j y := (eq_iff_eq_of_sign_sub_eq (hst j)).1 rfl
    subst ht
    exact sign_graph_eq hZ hcont hzero j hx hy
  · push Not at h
    exact sign_band_eq hZ hcont hmono hroots hGF hx h hy hst

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
