import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Complex

/-! # Injectivity of the map from the lifted complex

This file proves `SectionData.liftMap_injective`: the map `μ ↦ (x, Ψ(x, s))` from the
realization of the lifted complex to `|L| × ℝ` is injective.

Two points `μ`, `μ'` with the same image have the same projection `x`, and, since `Ψ(x, ·)`
is strictly increasing on the range of the mean heights, the same mean height. Both supports
lie in staircase sets over the face `ρ` whose open simplex contains `x`. The staircase
structure makes the mean heights over the individual vertices of `L` comparable
(`SectionData.colMean_cmp`), so equal total mean heights force equal mean heights over every
vertex. Over a vertex `v`, the coordinates of `μ` sit at the heights of two consecutive
sections, and no other height over `v` lies strictly between them; a quadratic moment
argument (`eq_of_moments`) then shows that the coordinates over `v` agree. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open AbstractSimplicialComplex Finset

/-- Two nonnegative weight vectors on finitely many distinct heights `h r`, with the same
total weight and the same weighted mean, are equal when the first is carried by the heights
`a`, `b` and the second by the heights `a'`, `b'`, and no height lies strictly between `a` and
`b` or strictly between `a'` and `b'`. -/
theorem eq_of_moments {ι : Type*} [Fintype ι] {h f f' : ι → ℝ} (hinj : Function.Injective h)
    {a b a' b' : ℝ} (hQ : ∀ r, 0 ≤ (h r - a) * (h r - b))
    (hQ' : ∀ r, 0 ≤ (h r - a') * (h r - b')) (hf : ∀ r, 0 ≤ f r) (hf' : ∀ r, 0 ≤ f' r)
    (hs : ∀ r, f r ≠ 0 → h r = a ∨ h r = b) (hs' : ∀ r, f' r ≠ 0 → h r = a' ∨ h r = b')
    (h0 : ∑ r, f r = ∑ r, f' r) (h1 : ∑ r, f r * h r = ∑ r, f' r * h r) : f = f' := by
  classical
  have hexp : ∀ (g : ι → ℝ) (p q : ℝ), ∑ r, g r * ((h r - p) * (h r - q)) =
      ∑ r, g r * h r ^ 2 - (p + q) * ∑ r, g r * h r + p * q * ∑ r, g r := by
    intro g p q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hzero : ∀ (g : ι → ℝ) (p q : ℝ), (∀ r, g r ≠ 0 → h r = p ∨ h r = q) →
      ∑ r, g r * ((h r - p) * (h r - q)) = 0 := by
    intro g p q hg
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : g r = 0
    · rw [hr, zero_mul]
    · rcases hg r hr with e | e <;> rw [e] <;> ring
  have e1 := hzero f a b hs
  have e2 : 0 ≤ ∑ r, f' r * ((h r - a) * (h r - b)) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hf' r) (hQ r)
  have e3 := hzero f' a' b' hs'
  have e4 : 0 ≤ ∑ r, f r * ((h r - a') * (h r - b')) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (hf r) (hQ' r)
  rw [hexp] at e1 e2 e3 e4
  rw [h0, h1] at e1 e4
  have e5 : ∑ r, f' r * ((h r - a) * (h r - b)) = 0 := by
    rw [hexp]
    linarith
  have hs'' : ∀ r, f' r ≠ 0 → h r = a ∨ h r = b := by
    intro r hr
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hf' r) (hQ r)).1 e5 r
      (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hr
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact Or.inl (sub_eq_zero.1 h'')
      · exact Or.inr (sub_eq_zero.1 h'')
  have hd : ∀ r, f r - f' r ≠ 0 → h r = a ∨ h r = b := by
    intro r hr
    by_cases hfr : f r = 0
    · exact hs'' r fun h' => hr (by rw [hfr, h', sub_zero])
    · exact hs r hfr
  have hd0 : ∑ r, (f r - f' r) = 0 := by rw [Finset.sum_sub_distrib, h0, sub_self]
  have hd1 : ∑ r, (f r - f' r) * h r = 0 := by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, h1, sub_self]
  funext r₀
  by_contra hne
  have hne' : f r₀ - f' r₀ ≠ 0 := sub_ne_zero.2 hne
  have key : ∀ e : ℝ, (∀ r, r ≠ r₀ → f r - f' r ≠ 0 → h r = e) →
      (f r₀ - f' r₀) * (h r₀ - e) = 0 := by
    intro e he
    have hsum : ∑ r, (f r - f' r) * (h r - e) = 0 := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, hd1, ← Finset.sum_mul, hd0, zero_mul, sub_self]
    rwa [Finset.sum_eq_single r₀ (fun r _ hr => by
      by_cases hdr : f r - f' r = 0
      · rw [hdr, zero_mul]
      · rw [he r hr hdr, sub_self, mul_zero]) (fun h' => absurd (Finset.mem_univ _) h')] at hsum
  have hinj' : ∀ r, r ≠ r₀ → h r ≠ h r₀ := fun r hr e => hr (hinj e)
  have hr₀ := hd r₀ hne'
  by_cases hab : a = b
  · subst hab
    have := key (h r₀ - 1) fun r hr hdr => by
      exfalso
      apply hinj' r hr
      rw [(hd r hdr).elim id id, hr₀.elim id id]
    rw [sub_sub_cancel, mul_one] at this
    exact hne' this
  · rcases hr₀ with ha | hb
    · have := key b fun r hr hdr => by
        rcases hd r hdr with e | e
        · exact absurd (e.trans ha.symm) (hinj' r hr)
        · exact e
      rw [ha] at this
      exact hne' ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab))
    · have := key a fun r hr hdr => by
        rcases hd r hdr with e | e
        · exact e
        · exact absurd (e.trans hb.symm) (hinj' r hr)
      rw [hb] at this
      exact hne' ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (Ne.symm hab)))

namespace SectionData

variable {m : ℕ} (D : SectionData m)

theorem colMean_eq_of {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) {v : Fin m} {a : ℝ}
    (h : ∀ r, 0 < μ ⟨v, r⟩ → D.ht ⟨v, r⟩ = a) : D.colMean μ v = D.projVec μ v * a := by
  unfold colMean projVec
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases (hμ ⟨v, r⟩).lt_or_eq with hr | hr
  · rw [h r hr]
  · rw [← hr, zero_mul, zero_mul]

theorem le_colMean_of {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) {v : Fin m} {a : ℝ}
    (h : ∀ r, 0 < μ ⟨v, r⟩ → a ≤ D.ht ⟨v, r⟩) : D.projVec μ v * a ≤ D.colMean μ v := by
  unfold colMean projVec
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rcases (hμ ⟨v, r⟩).lt_or_eq with hr | hr
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le
  · rw [← hr, zero_mul, zero_mul]

theorem colMean_le_of {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) {v : Fin m} {a : ℝ}
    (h : ∀ r, 0 < μ ⟨v, r⟩ → D.ht ⟨v, r⟩ ≤ a) : D.colMean μ v ≤ D.projVec μ v * a := by
  unfold colMean projVec
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rcases (hμ ⟨v, r⟩).lt_or_eq with hr | hr
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le
  · rw [← hr, zero_mul, zero_mul]

theorem mem_gen_of_pos {μ : D.LiftVertex → ℝ} {ρ : Finset (Fin m)} {j k c : ℕ}
    (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c) {w : D.LiftVertex} (hw : 0 < μ w) :
    w ∈ D.gen ρ j k c :=
  hsub ((mem_positiveCoordinates _ _).2 hw)

theorem eq_zero_of_notMem {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) {ρ : Finset (Fin m)}
    {j k c : ℕ} (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c) {v : Fin m} (hv : v ∉ ρ)
    (r : Fin (D.l {v})) : μ ⟨v, r⟩ = 0 := by
  rcases (hμ ⟨v, r⟩).lt_or_eq with hr | hr
  · exact absurd (D.mem_gen.1 (D.mem_gen_of_pos hsub hr)).1 hv
  · exact hr.symm

theorem projVec_eq_zero_of_notMem {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w)
    {ρ : Finset (Fin m)} {j k c : ℕ} (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c) {v : Fin m}
    (hv : v ∉ ρ) : D.projVec μ v = 0 :=
  Finset.sum_eq_zero fun r _ => D.eq_zero_of_notMem hμ hsub hv r

/-- Comparison of the mean heights over each vertex when the upper section of the first
staircase lies below the lower section of the second. -/
theorem colMean_le_of_le {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {μ μ' : D.LiftVertex → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w) (hproj : D.projVec μ' = D.projVec μ)
    {j k c j' k' c' : ℕ} (hjk : j ≤ k) (hjk' : j' ≤ k') (hk' : k' < D.l ρ) (hkj : k ≤ j')
    (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c)
    (hsub' : positiveCoordinates μ' ⊆ D.gen ρ j' k' c') (v : Fin m) :
    D.colMean μ v ≤ D.colMean μ' v := by
  calc D.colMean μ v ≤ D.projVec μ v * D.vertexZ ρ k v :=
        D.colMean_le_of hμ fun r hr =>
          D.ht_le_vertexZ hρ hjk (D.mem_gen_of_pos hsub hr) le_rfl (by omega)
    _ ≤ D.projVec μ v * D.vertexZ ρ j' v := by
        by_cases hv : v ∈ ρ
        · exact mul_le_mul_of_nonneg_left (D.vertexZ_mono hρ hv hkj (by omega))
            (D.projVec_nonneg hμ v)
        · rw [D.projVec_eq_zero_of_notMem hμ hsub hv, zero_mul, zero_mul]
    _ = D.projVec μ' v * D.vertexZ ρ j' v := by rw [hproj]
    _ ≤ D.colMean μ' v :=
        D.le_colMean_of hμ' fun r hr =>
          D.vertexZ_le_ht hρ hjk' hk' (D.mem_gen_of_pos hsub' hr) le_rfl

/-- Comparison of the mean heights over each vertex for two staircases between the same
sections with cuts `c < c'`. -/
theorem colMean_le_of_cut_lt {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {μ μ' : D.LiftVertex → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w) (hproj : D.projVec μ' = D.projVec μ)
    {j k c c' : ℕ} (hjk : j ≤ k) (hk : k < D.l ρ) (hcc : c < c')
    (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c)
    (hsub' : positiveCoordinates μ' ⊆ D.gen ρ j k c') (v : Fin m) :
    D.colMean μ' v ≤ D.colMean μ v := by
  by_cases hv : v.1 ≤ c
  · rw [D.colMean_eq_of hμ' (a := D.vertexZ ρ j v) fun r hr => by
      obtain ⟨-, h | h⟩ := D.mem_gen.1 (D.mem_gen_of_pos hsub' hr)
      · exact h.2
      · exact absurd h.1 (by simp only; omega), hproj]
    exact D.le_colMean_of hμ fun r hr =>
      D.vertexZ_le_ht hρ hjk hk (D.mem_gen_of_pos hsub hr) le_rfl
  · rw [D.colMean_eq_of hμ (a := D.vertexZ ρ k v) fun r hr => by
      obtain ⟨-, h | h⟩ := D.mem_gen.1 (D.mem_gen_of_pos hsub hr)
      · exact absurd h.1 (by simp only; omega)
      · exact h.2, ← hproj]
    exact D.colMean_le_of hμ' fun r hr =>
      D.ht_le_vertexZ hρ hjk (D.mem_gen_of_pos hsub' hr) le_rfl hk

/-- For two staircases between the same sections with the same cut, the mean heights over
the vertices other than the cut vertex agree. -/
theorem colMean_eq_of_ne_cut {ρ : Finset (Fin m)} {μ μ' : D.LiftVertex → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w) (hproj : D.projVec μ' = D.projVec μ)
    {j k c : ℕ} (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c)
    (hsub' : positiveCoordinates μ' ⊆ D.gen ρ j k c) {v : Fin m} (hv : v.1 ≠ c) :
    D.colMean μ v = D.colMean μ' v := by
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · have hcol : ∀ ν : D.LiftVertex → ℝ, positiveCoordinates ν ⊆ D.gen ρ j k c →
        ∀ r, 0 < ν ⟨v, r⟩ → D.ht ⟨v, r⟩ = D.vertexZ ρ j v := fun ν hν r hr => by
      obtain ⟨-, h | h⟩ := D.mem_gen.1 (D.mem_gen_of_pos hν hr)
      · exact h.2
      · exact absurd h.1 (by simp only; omega)
    rw [D.colMean_eq_of hμ (hcol μ hsub), D.colMean_eq_of hμ' (hcol μ' hsub'), hproj]
  · have hcol : ∀ ν : D.LiftVertex → ℝ, positiveCoordinates ν ⊆ D.gen ρ j k c →
        ∀ r, 0 < ν ⟨v, r⟩ → D.ht ⟨v, r⟩ = D.vertexZ ρ k v := fun ν hν r hr => by
      obtain ⟨-, h | h⟩ := D.mem_gen.1 (D.mem_gen_of_pos hν hr)
      · exact absurd h.1 (by simp only; omega)
      · exact h.2
    rw [D.colMean_eq_of hμ (hcol μ hsub), D.colMean_eq_of hμ' (hcol μ' hsub'), hproj]

/-- The mean heights over the vertices of two points carried by staircase sets over the same
face, with the same projection, are comparable. -/
theorem colMean_cmp {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {μ μ' : D.LiftVertex → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w) (hproj : D.projVec μ' = D.projVec μ)
    {j k c j' k' c' : ℕ} (hk : k < D.l ρ) (hk' : k' < D.l ρ) (hjk : k = j ∨ k = j + 1)
    (hjk' : k' = j' ∨ k' = j' + 1) (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c)
    (hsub' : positiveCoordinates μ' ⊆ D.gen ρ j' k' c') :
    (∀ v, D.colMean μ v ≤ D.colMean μ' v) ∨ (∀ v, D.colMean μ' v ≤ D.colMean μ v) := by
  have hjk₀ : j ≤ k := by omega
  have hjk₀' : j' ≤ k' := by omega
  rcases le_or_gt k j' with h1 | h1
  · exact Or.inl (D.colMean_le_of_le hρ hμ hμ' hproj hjk₀ hjk₀' hk' h1 hsub hsub')
  rcases le_or_gt k' j with h2 | h2
  · exact Or.inr (D.colMean_le_of_le hρ hμ' hμ hproj.symm hjk₀' hjk₀ hk h2 hsub' hsub)
  obtain rfl : j' = j := by omega
  obtain rfl : k' = k := by omega
  rcases lt_trichotomy c c' with h | rfl | h
  · exact Or.inr (D.colMean_le_of_cut_lt hρ hμ hμ' hproj hjk₀ hk h hsub hsub')
  · by_cases hcut : ∃ v₀ : Fin m, v₀.1 = c
    · obtain ⟨v₀, hv₀⟩ := hcut
      have hother : ∀ v, v ≠ v₀ → D.colMean μ v = D.colMean μ' v := fun v hv =>
        D.colMean_eq_of_ne_cut hμ hμ' hproj hsub hsub' fun h => hv (Fin.ext (h.trans hv₀.symm))
      rcases le_total (D.colMean μ v₀) (D.colMean μ' v₀) with h | h
      · refine Or.inl fun v => ?_
        by_cases hv : v = v₀
        · rw [hv]; exact h
        · exact (hother v hv).le
      · refine Or.inr fun v => ?_
        by_cases hv : v = v₀
        · rw [hv]; exact h
        · exact (hother v hv).ge
    · push Not at hcut
      exact Or.inl fun v => (D.colMean_eq_of_ne_cut hμ hμ' hproj hsub hsub' (hcut v)).le
  · exact Or.inl (D.colMean_le_of_cut_lt hρ hμ' hμ hproj.symm hjk₀ hk h hsub' hsub)

/-- No height over a vertex `v ∈ ρ` lies strictly between the heights of the two sections
of an admissible staircase. -/
theorem sq_nonneg_heights {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {v : Fin m} (hv : v ∈ ρ)
    {j k : ℕ} (hk : k < D.l ρ) (hjk : k = j ∨ k = j + 1) (r : Fin (D.l {v})) :
    0 ≤ (D.ht ⟨v, r⟩ - D.vertexZ ρ j v) * (D.ht ⟨v, r⟩ - D.vertexZ ρ k v) := by
  rcases hjk with rfl | rfl
  · exact mul_self_nonneg _
  · have hmono := D.vertexZ_mono hρ hv (Nat.le_succ j) hk
    rcases D.ht_le_or_le hρ hv hk r with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)

/-- Two points carried by admissible staircase sets over the same face `ρ`, with the same
projection and the same mean height, are equal. -/
theorem eq_of_staircase {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {μ μ' : D.LiftVertex → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w) (hproj : D.projVec μ' = D.projVec μ)
    (hmean : D.meanHt μ = D.meanHt μ') {j k c j' k' c' : ℕ} (hk : k < D.l ρ)
    (hk' : k' < D.l ρ) (hjk : k = j ∨ k = j + 1) (hjk' : k' = j' ∨ k' = j' + 1)
    (hsub : positiveCoordinates μ ⊆ D.gen ρ j k c)
    (hsub' : positiveCoordinates μ' ⊆ D.gen ρ j' k' c') : μ = μ' := by
  have hcol : ∀ v, D.colMean μ v = D.colMean μ' v := by
    rcases D.colMean_cmp hρ hμ hμ' hproj hk hk' hjk hjk' hsub hsub' with h | h
    · have := (Finset.sum_eq_sum_iff_of_le fun v _ => h v).1
        (by rw [D.sum_colMean, D.sum_colMean, hmean])
      exact fun v => this v (Finset.mem_univ _)
    · have := (Finset.sum_eq_sum_iff_of_le fun v _ => h v).1
        (by rw [D.sum_colMean, D.sum_colMean, hmean])
      exact fun v => (this v (Finset.mem_univ _)).symm
  funext w
  obtain ⟨v, r⟩ := w
  by_cases hv : v ∈ ρ
  · have hs : ∀ (ν : D.LiftVertex → ℝ) (j k c : ℕ), (∀ w, 0 ≤ ν w) →
        positiveCoordinates ν ⊆ D.gen ρ j k c → ∀ r : Fin (D.l {v}), ν ⟨v, r⟩ ≠ 0 →
          D.ht ⟨v, r⟩ = D.vertexZ ρ j v ∨ D.ht ⟨v, r⟩ = D.vertexZ ρ k v := by
      intro ν j k c hν hνs r hr
      obtain ⟨-, h | h⟩ := D.mem_gen.1 (D.mem_gen_of_pos hνs (lt_of_le_of_ne (hν _) (Ne.symm hr)))
      · exact Or.inl h.2
      · exact Or.inr h.2
    have := eq_of_moments (h := fun r : Fin (D.l {v}) => D.ht ⟨v, r⟩)
      (f := fun r => μ ⟨v, r⟩) (f' := fun r => μ' ⟨v, r⟩) (D.ht_injective v)
      (D.sq_nonneg_heights hρ hv hk hjk) (D.sq_nonneg_heights hρ hv hk' hjk')
      (fun r => hμ _) (fun r => hμ' _) (hs μ j k c hμ hsub) (hs μ' j' k' c' hμ' hsub')
      (congrFun hproj v).symm (hcol v)
    exact congrFun this r
  · rw [D.eq_zero_of_notMem hμ hsub hv, D.eq_zero_of_notMem hμ' hsub' hv]

/-- The map from the realization of the lifted complex to `|L| × ℝ` is injective. -/
theorem liftMap_injective : Function.Injective D.liftMap := by
  intro μ μ' h
  have hp : D.proj μ = D.proj μ' := congrArg Prod.fst h
  have hpv : D.projVec μ'.1 = D.projVec μ.1 := (congrArg Subtype.val hp).symm
  have hs : D.sectionInterp (D.proj μ, D.meanHt μ.1) =
      D.sectionInterp (D.proj μ', D.meanHt μ'.1) := congrArg Prod.snd h
  obtain ⟨j, k, c, hj, hk, hjk, hsub⟩ := D.exists_gen_of_mem μ
  obtain ⟨j', k', c', hj', hk', hjk', hsub'⟩ := D.exists_gen_of_mem μ'
  have hI := D.meanHt_mem_Icc μ
  have hI' := D.meanHt_mem_Icc μ'
  rw [hpv] at hj' hk' hsub' hI'
  rw [← hp] at hI' hs
  set ρ := positiveCoordinates (D.projVec μ.1) with hρdef
  have hρ : ρ ∈ D.L := (D.proj μ).2.2.2
  have hx : D.proj μ ∈ openSimplex D.L ρ := rfl
  rw [D.sectionInterp_eq hx, D.sectionInterp_eq hx] at hs
  have hmean : D.meanHt μ.1 = D.meanHt μ'.1 :=
    (interp_strictMonoOn (fun i j hij hj => D.avgZ_strictMono hρ hx hij hj)
      (fun i j hij hj => D.Z_strictMono hρ hx hij hj)).injOn hI hI' hs
  exact Subtype.ext (D.eq_of_staircase hρ μ.2.1 μ'.2.1 hpv hmean hk hk' hjk hjk' hsub hsub')

end SectionData

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
