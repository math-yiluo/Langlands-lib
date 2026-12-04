import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Complex

/-! # The image of the map from the lifted complex

This file proves `SectionData.exists_liftMap_eq`: every point `(x, t)` of `|L| × ℝ` whose
height `t` lies between the first and the last section over the face `ρ` whose open simplex
contains `x` is the image of a point of the realization of the lifted complex.

Since `Ψ(x, ·)` attains `t` at some `s` between the vertex averages of the first and the
last section, it suffices to find a point with projection `x` and mean height `s`. Choose
consecutive sections `j`, `k` with vertex averages around `s`, and move the coordinates of
`x` from the lifted vertices at the heights of section `j` to those at the heights of
section `k`, one vertex at a time starting with the largest vertex (`moved`, `pathVec`). At
each time the support lies in a staircase set, and the mean height moves continuously from
the vertex average of section `j` to that of section `k`; the intermediate value theorem
gives the required time. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open AbstractSimplicialComplex Finset

variable {m : ℕ}

/-- The part of the coordinate `x v` that has been moved at time `u`, when the coordinates
are moved one vertex at a time, from the largest vertex down, at unit speed. -/
def moved (x : Fin m → ℝ) (u : ℝ) (v : Fin m) : ℝ :=
  max 0 (min (x v) (u - ∑ v' ∈ Ioi v, x v'))

theorem moved_nonneg (x : Fin m → ℝ) (u : ℝ) (v : Fin m) : 0 ≤ moved x u v :=
  le_max_left _ _

theorem moved_le {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) (u : ℝ) (v : Fin m) :
    moved x u v ≤ x v :=
  max_le (hx v) (min_le_left _ _)

theorem moved_zero {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) (v : Fin m) : moved x 0 v = 0 := by
  have h : 0 ≤ ∑ v' ∈ Ioi v, x v' := Finset.sum_nonneg fun v' _ => hx v'
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

theorem moved_one {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) (hs : ∑ v, x v = 1) (v : Fin m) :
    moved x 1 v = x v := by
  have h : x v + ∑ v' ∈ Ioi v, x v' ≤ 1 := by
    rw [← hs, ← Finset.sum_insert Finset.notMem_Ioi_self]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx _
  unfold moved
  rw [min_eq_left (by linarith), max_eq_right (hx v)]

/-- Once some coordinate has started to move, all coordinates at larger vertices have moved
completely. -/
theorem moved_eq_of_pos {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) {u : ℝ} {v v' : Fin m}
    (hvv : v < v') (h : 0 < moved x u v) : moved x u v' = x v' := by
  have h1 : ∑ v'' ∈ Ioi v, x v'' < u := by
    by_contra hc
    push Not at hc
    unfold moved at h
    rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))] at h
    exact lt_irrefl _ h
  have h2 : x v' + ∑ v'' ∈ Ioi v', x v'' ≤ ∑ v'' ∈ Ioi v, x v'' := by
    rw [← Finset.sum_insert Finset.notMem_Ioi_self]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => hx _
    rw [Finset.mem_Ioi]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hvv
    · exact hvv.trans (Finset.mem_Ioi.1 hy)
  unfold moved
  rw [min_eq_left (by linarith), max_eq_right (hx v')]

theorem continuous_moved (x : Fin m → ℝ) (v : Fin m) : Continuous fun u => moved x u v :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

namespace SectionData

variable (D : SectionData m)

theorem sum_ite_ht {v : Fin m} {a : ℝ} {r₀ : Fin (D.l {v})} (h₀ : D.ht ⟨v, r₀⟩ = a)
    (g : Fin (D.l {v}) → ℝ) : ∑ r, (if D.ht ⟨v, r⟩ = a then g r else 0) = g r₀ := by
  rw [Finset.sum_eq_single r₀]
  · rw [ite_eq_left_iff]
    intro h
    exact absurd h₀ h
  · intro r _ hr
    rw [ite_eq_right_iff]
    intro h
    exact absurd (D.ht_injective v (h.trans h₀.symm)) hr
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The point at time `u` of the path moving the coordinates of `x` from the heights of
section `j` over `ρ` to the heights of section `k`. -/
def pathVec (x : Fin m → ℝ) (ρ : Finset (Fin m)) (j k : ℕ) (u : ℝ) (w : D.LiftVertex) : ℝ :=
  (if D.ht w = D.vertexZ ρ j w.1 then x w.1 - moved x u w.1 else 0) +
    (if D.ht w = D.vertexZ ρ k w.1 then moved x u w.1 else 0)

theorem pathVec_nonneg {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) (ρ : Finset (Fin m)) (j k : ℕ)
    (u : ℝ) (w : D.LiftVertex) : 0 ≤ D.pathVec x ρ j k u w :=
  add_nonneg (ite_nonneg (sub_nonneg.2 (moved_le hx u w.1)) le_rfl)
    (ite_nonneg (moved_nonneg x u w.1) le_rfl)

theorem pathVec_of_notMem {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v) {ρ : Finset (Fin m)}
    (hxρ : positiveCoordinates x = ρ) (j k : ℕ) (u : ℝ) {w : D.LiftVertex} (hw : w.1 ∉ ρ) :
    D.pathVec x ρ j k u w = 0 := by
  have h0 : x w.1 = 0 := eq_zero_of_notMem_positiveCoordinates hx (by rw [hxρ]; exact hw)
  have h1 : moved x u w.1 = 0 :=
    le_antisymm ((moved_le hx u w.1).trans h0.le) (moved_nonneg x u w.1)
  simp [pathVec, h0, h1]

theorem projVec_pathVec {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {x : Fin m → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hxρ : positiveCoordinates x = ρ) {j k : ℕ} (hj : j < D.l ρ)
    (hk : k < D.l ρ) (u : ℝ) : D.projVec (D.pathVec x ρ j k u) = x := by
  funext v
  by_cases hv : v ∈ ρ
  · obtain ⟨rj, hrj⟩ := D.exists_row hρ hv hj
    obtain ⟨rk, hrk⟩ := D.exists_row hρ hv hk
    unfold projVec pathVec
    rw [Finset.sum_add_distrib, D.sum_ite_ht hrj, D.sum_ite_ht hrk]
    ring
  · unfold projVec
    rw [Finset.sum_eq_zero fun r _ => D.pathVec_of_notMem hx hxρ j k u (w := ⟨v, r⟩) hv]
    exact (eq_zero_of_notMem_positiveCoordinates hx (by rw [hxρ]; exact hv)).symm

theorem meanHt_pathVec {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {x : Fin m → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hxρ : positiveCoordinates x = ρ) {j k : ℕ} (hj : j < D.l ρ)
    (hk : k < D.l ρ) (u : ℝ) :
    D.meanHt (D.pathVec x ρ j k u) = ∑ v, ((x v - moved x u v) * D.vertexZ ρ j v +
      moved x u v * D.vertexZ ρ k v) := by
  rw [← D.sum_colMean]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ ρ
  · obtain ⟨rj, hrj⟩ := D.exists_row hρ hv hj
    obtain ⟨rk, hrk⟩ := D.exists_row hρ hv hk
    unfold colMean pathVec
    simp only [add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, D.sum_ite_ht hrj, D.sum_ite_ht hrk, hrj, hrk]
  · have h0 : x v = 0 := eq_zero_of_notMem_positiveCoordinates hx (by rw [hxρ]; exact hv)
    have h1 : moved x u v = 0 :=
      le_antisymm ((moved_le hx u v).trans h0.le) (moved_nonneg x u v)
    unfold colMean
    rw [Finset.sum_eq_zero fun r _ => by
      rw [D.pathVec_of_notMem hx hxρ j k u (w := ⟨v, r⟩) hv, zero_mul], h0, h1]
    ring

/-- At every time, the support of the path lies in a staircase set. -/
theorem positiveCoordinates_pathVec_subset {x : Fin m → ℝ} (hx : ∀ v, 0 ≤ x v)
    {ρ : Finset (Fin m)} (hxρ : positiveCoordinates x = ρ) (j k : ℕ) (u : ℝ) :
    positiveCoordinates (D.pathVec x ρ j k u) ⊆
      D.gen ρ j k ((ρ.filter fun v => moved x u v < x v).sup Fin.val) := by
  intro w hw
  have hpos : 0 < D.pathVec x ρ j k u w := (mem_positiveCoordinates _ _).1 hw
  have hwρ : w.1 ∈ ρ := by
    by_contra h
    rw [D.pathVec_of_notMem hx hxρ j k u h] at hpos
    exact lt_irrefl _ hpos
  rw [D.mem_gen]
  refine ⟨hwρ, ?_⟩
  by_cases h1 : D.ht w = D.vertexZ ρ j w.1 ∧ 0 < x w.1 - moved x u w.1
  · refine Or.inl ⟨Finset.le_sup (f := Fin.val) (Finset.mem_filter.2 ⟨hwρ, ?_⟩), h1.1⟩
    linarith [h1.2]
  · have hA : (if D.ht w = D.vertexZ ρ j w.1 then x w.1 - moved x u w.1 else 0) ≤ 0 := by
      split_ifs with h
      · exact not_lt.1 fun h' => h1 ⟨h, h'⟩
      · exact le_rfl
    have hB : 0 < (if D.ht w = D.vertexZ ρ k w.1 then moved x u w.1 else 0) := by
      unfold pathVec at hpos
      linarith
    have hk : D.ht w = D.vertexZ ρ k w.1 := by
      by_contra h
      rw [ite_eq_right (fun h' => h h')] at hB
      exact lt_irrefl _ hB
    rw [ite_eq_left hk] at hB
    refine Or.inr ⟨Finset.sup_le fun v hv => ?_, hk⟩
    obtain ⟨-, hv⟩ := Finset.mem_filter.1 hv
    by_contra hlt
    push Not at hlt
    exact (ne_of_lt hv) (moved_eq_of_pos hx (Fin.lt_def.2 hlt) hB)

/-- A point of `|L|` and a value between the vertex averages of the first and the last
section over its face are the projection and the mean height of a point of the
realization of the lifted complex. -/
theorem exists_meanHt_eq (x : D.L.FiniteRealization)
    (hn : 0 < D.l (positiveCoordinates x.1)) {s : ℝ}
    (hs : s ∈ Set.Icc (D.avgZ (positiveCoordinates x.1) 0 x)
      (D.avgZ (positiveCoordinates x.1) (D.l (positiveCoordinates x.1) - 1) x)) :
    ∃ μ : D.liftComplex.FiniteRealization, D.projVec μ.1 = x.1 ∧ D.meanHt μ.1 = s := by
  classical
  set ρ := positiveCoordinates x.1 with hρdef
  have hρ : ρ ∈ D.L := x.2.2.2
  set n := D.l ρ with hndef
  let P : ℕ → Prop := fun i => D.avgZ ρ i x ≤ s
  set j := Nat.findGreatest P (n - 1) with hjdef
  have hjle : j ≤ n - 1 := Nat.findGreatest_le _
  have hPj : D.avgZ ρ j x ≤ s := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hs.1
  set k := min (j + 1) (n - 1) with hkdef
  have hj : j < n := by omega
  have hk : k < n := by omega
  have hjk : k = j ∨ k = j + 1 := by omega
  have hsk : s ≤ D.avgZ ρ k x := by
    by_cases h : j + 1 ≤ n - 1
    · have hk' : k = j + 1 := by omega
      rw [hk']
      exact (not_le.1 (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) h)).le
    · have hk' : k = n - 1 := by omega
      rw [hk']
      exact hs.2
  have hx : ∀ v, 0 ≤ x.1 v := x.2.1
  let Φ : ℝ → ℝ := fun u => ∑ v, ((x.1 v - moved x.1 u v) * D.vertexZ ρ j v +
    moved x.1 u v * D.vertexZ ρ k v)
  have hΦc : Continuous Φ := continuous_finsetSum _ fun v _ =>
    ((continuous_const.sub (continuous_moved x.1 v)).mul continuous_const).add
      ((continuous_moved x.1 v).mul continuous_const)
  have hΦ0 : Φ 0 = D.avgZ ρ j x := by
    simp only [Φ, moved_zero hx, sub_zero, zero_mul, add_zero]
    rfl
  have hΦ1 : Φ 1 = D.avgZ ρ k x := by
    simp only [Φ, moved_one hx x.2.2.1, sub_self, zero_mul, zero_add]
    rfl
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc zero_le_one hΦc.continuousOn
    (show s ∈ Set.Icc (Φ 0) (Φ 1) by rw [hΦ0, hΦ1]; exact ⟨hPj, hsk⟩)
  have hproj := D.projVec_pathVec hρ hx rfl hj hk u
  have hsum : ∑ w, D.pathVec x.1 ρ j k u w = 1 := by
    rw [← D.sum_projVec, hproj]
    exact x.2.2.1
  refine ⟨⟨D.pathVec x.1 ρ j k u, D.pathVec_nonneg hx ρ j k u, hsum,
    positiveCoordinates_nonempty_of (D.pathVec_nonneg hx ρ j k u) hsum, ρ, hρ, j, k, _, hj, hk,
    hjk, D.positiveCoordinates_pathVec_subset hx rfl j k u⟩, hproj, ?_⟩
  rw [D.meanHt_pathVec hρ hx rfl hj hk u]
  exact hu

/-- Every point `(x, t)` with `t` between the first and the last section over the face
whose open simplex contains `x` is in the image of the map from the lifted complex. -/
theorem exists_liftMap_eq (x : D.L.FiniteRealization) (hn : 0 < D.l (positiveCoordinates x.1))
    {t : ℝ} (ht : t ∈ Set.Icc (D.Z (positiveCoordinates x.1) 0 x)
      (D.Z (positiveCoordinates x.1) (D.l (positiveCoordinates x.1) - 1) x)) :
    ∃ μ : D.liftComplex.FiniteRealization, D.liftMap μ = (x, t) := by
  set ρ := positiveCoordinates x.1 with hρdef
  have hρ : ρ ∈ D.L := x.2.2.2
  have hx : x ∈ openSimplex D.L ρ := rfl
  obtain ⟨s, hs, hst⟩ := exists_interp_eq (b := fun i => D.Z ρ i x)
    (fun i j hij hj => D.avgZ_strictMono hρ hx hij hj) hn ht
  obtain ⟨μ, hμx, hμs⟩ := D.exists_meanHt_eq x hn hs
  have hp : D.proj μ = x := Subtype.ext hμx
  refine ⟨μ, ?_⟩
  change (D.proj μ, D.sectionInterp (D.proj μ, D.meanHt μ.1)) = (x, t)
  rw [hp, hμs, D.sectionInterp_eq hx]
  exact congrArg _ hst

end SectionData

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
