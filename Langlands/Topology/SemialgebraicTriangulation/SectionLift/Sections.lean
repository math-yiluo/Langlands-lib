import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Interpolation
import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Realization

/-! # Ordered sections over the faces of a finite simplicial complex

The structure `SectionData` bundles the data and the hypotheses on the sections in
`Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement`: a finite
abstract simplicial complex `L` on `Fin m`, and for each face `τ` strictly ordered functions
`ζ τ 0 < ζ τ 1 < ⋯` on the open simplex of `τ`, continuous on its closure, whose values over
a face `ρ ⊆ τ` are the values of the functions over `ρ`, and any two of which differ at a
vertex point of `τ`.

The main results are:

* `SectionData.exists_restrictMap`: over the closure of the open simplex of a face
  `ρ ⊆ τ`, the `i`-th function over `τ` coincides with the `κ i`-th function over `ρ`,
  for a map `κ` that starts at `0`, ends at the last index and moves by steps `0` or `1`;
* `SectionData.continuous_sectionInterp`: the function `Ψ(x, s)` that interpolates, over
  the open simplex of `ρ` containing `x`, affinely in `s` between the values `ζ ρ i x` placed
  at the averages `∑ v, x v ζ ρ i (e_v)` of their vertex values, is continuous on
  `|L| × ℝ`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open AbstractSimplicialComplex Finset

/-- The data and hypotheses on the sections in `SectionLiftTriangulationStatement`. -/
structure SectionData (m : ℕ) where
  /-- The base complex. -/
  L : AbstractSimplicialComplex (Fin m)
  /-- The number of sections over each finite set of vertices. -/
  l : Finset (Fin m) → ℕ
  /-- The sections. -/
  ζ : (τ : Finset (Fin m)) → Fin (l τ) → L.FiniteRealization → ℝ
  cont : ∀ τ ∈ L, ∀ j, ContinuousOn (ζ τ j) (closure (openSimplex L τ))
  mono : ∀ τ ∈ L, ∀ x ∈ openSimplex L τ, StrictMono fun j => ζ τ j x
  restrict : ∀ τ ∈ L, ∀ ρ ∈ L, ρ ⊆ τ → ∀ x ∈ openSimplex L ρ,
    Set.range (fun j => ζ τ j x) = Set.range (fun k => ζ ρ k x)
  sep : ∀ τ ∈ L, ∀ j k : Fin (l τ), j ≠ k → ∃ v ∈ τ,
    ζ τ j (vertexPoint L v) ≠ ζ τ k (vertexPoint L v)

namespace SectionData

variable {m : ℕ} (D : SectionData m)

/-- The sections indexed by natural numbers, extended by `0` beyond the last index. -/
def Z (τ : Finset (Fin m)) (i : ℕ) (x : D.L.FiniteRealization) : ℝ :=
  if h : i < D.l τ then D.ζ τ ⟨i, h⟩ x else 0

theorem Z_of_lt {τ : Finset (Fin m)} {i : ℕ} (h : i < D.l τ) (x : D.L.FiniteRealization) :
    D.Z τ i x = D.ζ τ ⟨i, h⟩ x := by
  simp [Z, h]

theorem Z_of_le {τ : Finset (Fin m)} {i : ℕ} (h : D.l τ ≤ i) (x : D.L.FiniteRealization) :
    D.Z τ i x = 0 := by
  simp [Z, not_lt.2 h]

theorem continuousOn_Z {τ : Finset (Fin m)} (hτ : τ ∈ D.L) (i : ℕ) :
    ContinuousOn (D.Z τ i) (closure (openSimplex D.L τ)) := by
  by_cases h : i < D.l τ
  · exact (D.cont τ hτ ⟨i, h⟩).congr fun x _ => D.Z_of_lt h x
  · exact continuousOn_const.congr fun x _ => D.Z_of_le (not_lt.1 h) x

theorem Z_strictMono {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ openSimplex D.L τ) {i j : ℕ} (hij : i < j) (hj : j < D.l τ) :
    D.Z τ i x < D.Z τ j x := by
  rw [D.Z_of_lt (hij.trans hj), D.Z_of_lt hj]
  exact D.mono τ hτ x hx (Fin.mk_lt_mk.2 hij)

theorem Z_mono_closure {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ closure (openSimplex D.L τ)) {i j : ℕ} (hij : i ≤ j) (hj : j < D.l τ) :
    D.Z τ i x ≤ D.Z τ j x :=
  le_on_closure (fun y hy => by
      rcases hij.lt_or_eq with h | h
      · exact (D.Z_strictMono hτ hy h hj).le
      · rw [h]) (D.continuousOn_Z hτ i) (D.continuousOn_Z hτ j) hx

/-- Over the closure of the open simplex of a face `ρ ⊆ τ`, each section over `τ` is a
section over `ρ`. -/
theorem exists_restrict_index {τ ρ : Finset (Fin m)} (hτ : τ ∈ D.L) (hρ : ρ ∈ D.L)
    (hρτ : ρ ⊆ τ) (i : Fin (D.l τ)) :
    ∃ k : Fin (D.l ρ), ∀ x ∈ closure (openSimplex D.L ρ), D.ζ τ i x = D.ζ ρ k x := by
  obtain ⟨x₀, hx₀⟩ := openSimplex_nonempty D.L hρ
  obtain ⟨k, hk⟩ : D.ζ τ i x₀ ∈ Set.range fun k => D.ζ ρ k x₀ := by
    rw [← D.restrict τ hτ ρ hρ hρτ x₀ hx₀]
    exact ⟨i, rfl⟩
  have hsub := closure_openSimplex_mono D.L hτ hρτ
  have hci : ContinuousOn (D.ζ τ i) (closure (openSimplex D.L ρ)) := (D.cont τ hτ i).mono hsub
  have hcl : IsClosed (closure (openSimplex D.L ρ)) := isClosed_closure
  set u := {x ∈ closure (openSimplex D.L ρ) | D.ζ τ i x = D.ζ ρ k x} with hu
  set v := ⋃ k' ∈ (Finset.univ.erase k : Finset (Fin (D.l ρ))),
    {x ∈ closure (openSimplex D.L ρ) | D.ζ τ i x = D.ζ ρ k' x} with hv
  have huc : IsClosed u := hcl.isClosed_eq hci (D.cont ρ hρ k)
  have hvc : IsClosed v := isClosed_biUnion_finset fun k' _ =>
    hcl.isClosed_eq hci (D.cont ρ hρ k')
  have hcover : openSimplex D.L ρ ⊆ u ∪ v := by
    intro x hx
    obtain ⟨k', hk'⟩ : D.ζ τ i x ∈ Set.range fun k => D.ζ ρ k x := by
      rw [← D.restrict τ hτ ρ hρ hρτ x hx]
      exact ⟨i, rfl⟩
    by_cases hkk : k' = k
    · subst hkk
      exact Or.inl ⟨subset_closure hx, hk'.symm⟩
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.2 ⟨hkk, Finset.mem_univ _⟩)
        ⟨subset_closure hx, hk'.symm⟩)
  have hdisj : openSimplex D.L ρ ∩ (u ∩ v) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hxu hxv
    obtain ⟨k', hk', hxk'⟩ := Set.mem_iUnion₂.1 hxv
    have h1 : D.ζ ρ k x = D.ζ ρ k' x := hxu.2.symm.trans hxk'.2
    exact (Finset.mem_erase.1 hk').1 ((D.mono ρ hρ x hx).injective h1).symm
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_openSimplex D.L ρ))
    u v huc hvc hcover hdisj with h | h
  · refine ⟨k, ?_⟩
    have heq : Set.EqOn (D.ζ τ i) (D.ζ ρ k) (openSimplex D.L ρ) := fun x hx => (h hx).2
    exact heq.of_subset_closure hci (D.cont ρ hρ k) subset_closure le_rfl
  · exfalso
    have hx₀v := h hx₀
    have hx₀u : x₀ ∈ u := ⟨subset_closure hx₀, hk.symm⟩
    have : x₀ ∈ openSimplex D.L ρ ∩ (u ∩ v) := ⟨hx₀, hx₀u, hx₀v⟩
    rw [hdisj] at this
    exact this

/-- A monotone map between initial segments of `ℕ` hitting every value starts at `0`, ends
at the last value and moves by steps `0` or `1`. -/
theorem steps_of_monotone_surjective {n n' : ℕ} {f : ℕ → ℕ}
    (hmono : ∀ i j, i ≤ j → j < n → f i ≤ f j) (hlt : ∀ i, i < n → f i < n')
    (hsurj : ∀ k, k < n' → ∃ i, i < n ∧ f i = k) :
    (n = 0 ↔ n' = 0) ∧ (0 < n → f 0 = 0) ∧
      (∀ i, i + 1 < n → f (i + 1) = f i ∨ f (i + 1) = f i + 1) ∧
      (0 < n → f (n - 1) = n' - 1) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun hn => ?_, fun i hi => ?_, fun hn => ?_⟩
  · by_contra h'
    obtain ⟨i, hi, -⟩ := hsurj 0 (Nat.pos_of_ne_zero h')
    omega
  · by_contra h'
    have := hlt 0 (Nat.pos_of_ne_zero h')
    omega
  · obtain ⟨i, hi, hfi⟩ := hsurj 0 (by have := hlt 0 hn; omega)
    have := hmono 0 i (Nat.zero_le _) hi
    omega
  · have h1 := hmono i (i + 1) (Nat.le_succ _) hi
    by_contra h'
    have h2 : f i + 1 < f (i + 1) := by omega
    obtain ⟨i', hi', hfi'⟩ := hsurj (f i + 1) (by have := hlt (i + 1) hi; omega)
    rcases le_or_gt i' i with h3 | h3
    · have := hmono i' i h3 (by omega)
      omega
    · have := hmono (i + 1) i' h3 hi'
      omega
  · have h1 := hlt (n - 1) (by omega)
    obtain ⟨i, hi, hfi⟩ := hsurj (n' - 1) (by omega)
    have := hmono i (n - 1) (by omega) (by omega)
    omega

/-- The restriction map of indices from the sections over `τ` to those over a face
`ρ ⊆ τ`. -/
theorem exists_restrictMap {τ ρ : Finset (Fin m)} (hτ : τ ∈ D.L) (hρ : ρ ∈ D.L)
    (hρτ : ρ ⊆ τ) :
    ∃ κ : ℕ → ℕ, (D.l τ = 0 ↔ D.l ρ = 0) ∧ κ 0 = 0 ∧
      (∀ i, i + 1 < D.l τ → κ (i + 1) = κ i ∨ κ (i + 1) = κ i + 1) ∧
      κ (D.l τ - 1) = D.l ρ - 1 ∧ (∀ i, i < D.l τ → κ i < D.l ρ) ∧
      (∀ i, ∀ x ∈ closure (openSimplex D.L ρ), D.Z τ i x = D.Z ρ (κ i) x) := by
  choose κ₀ hκ₀ using D.exists_restrict_index hτ hρ hρτ
  let κ : ℕ → ℕ := fun i => if h : i < D.l τ then (κ₀ ⟨i, h⟩).1 else D.l ρ
  have hκ : ∀ i (h : i < D.l τ), κ i = (κ₀ ⟨i, h⟩).1 := fun i h => by simp [κ, h]
  obtain ⟨x₀, hx₀⟩ := openSimplex_nonempty D.L hρ
  have hx₀τ : x₀ ∈ closure (openSimplex D.L τ) :=
    closure_openSimplex_mono D.L hτ hρτ (subset_closure hx₀)
  have hZ : ∀ i, ∀ x ∈ closure (openSimplex D.L ρ), D.Z τ i x = D.Z ρ (κ i) x := by
    intro i x hx
    by_cases h : i < D.l τ
    · rw [D.Z_of_lt h, hκ i h, D.Z_of_lt (κ₀ ⟨i, h⟩).2]
      exact hκ₀ ⟨i, h⟩ x hx
    · rw [D.Z_of_le (not_lt.1 h), D.Z_of_le]
      simp [κ, h]
  have hlt : ∀ i, i < D.l τ → κ i < D.l ρ := fun i h => by rw [hκ i h]; exact (κ₀ _).2
  have hmono : ∀ i j, i ≤ j → j < D.l τ → κ i ≤ κ j := by
    intro i j hij hj
    have h1 := D.Z_mono_closure hτ hx₀τ hij hj
    rw [hZ i x₀ (subset_closure hx₀), hZ j x₀ (subset_closure hx₀)] at h1
    by_contra h2
    have := D.Z_strictMono hρ hx₀ (not_le.1 h2) (hlt i (lt_of_le_of_lt hij hj))
    linarith
  have hsurj : ∀ k, k < D.l ρ → ∃ i, i < D.l τ ∧ κ i = k := by
    intro k hk
    obtain ⟨i, hi⟩ : D.ζ ρ ⟨k, hk⟩ x₀ ∈ Set.range fun j => D.ζ τ j x₀ := by
      rw [D.restrict τ hτ ρ hρ hρτ x₀ hx₀]
      exact ⟨_, rfl⟩
    refine ⟨i.1, i.2, ?_⟩
    have h1 : D.Z τ i.1 x₀ = D.Z ρ k x₀ := by
      rw [D.Z_of_lt i.2, D.Z_of_lt hk]
      exact hi
    rw [hZ i.1 x₀ (subset_closure hx₀)] at h1
    by_contra h2
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · have := D.Z_strictMono hρ hx₀ h3 hk
      linarith
    · have := D.Z_strictMono hρ hx₀ h3 (hlt i.1 i.2)
      linarith
  obtain ⟨hzero, h0, hstep, hlast⟩ := steps_of_monotone_surjective hmono hlt hsurj
  refine ⟨κ, hzero, ?_, hstep, ?_, hlt, hZ⟩
  · by_cases h : 0 < D.l τ
    · exact h0 h
    · have h' : D.l τ = 0 := by omega
      have := hzero.1 h'
      simp [κ, h', this]
  · by_cases h : 0 < D.l τ
    · exact hlast h
    · have h' : D.l τ = 0 := by omega
      have := hzero.1 h'
      simp [κ, h', this]

/-- The average of the vertex values of the `i`-th section over `τ`, weighted by the
barycentric coordinates of `x`. -/
def avgZ (τ : Finset (Fin m)) (i : ℕ) (x : D.L.FiniteRealization) : ℝ :=
  ∑ v, x.1 v * D.Z τ i (vertexPoint D.L v)

theorem continuous_avgZ (τ : Finset (Fin m)) (i : ℕ) : Continuous (D.avgZ τ i) := by
  unfold avgZ
  exact continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).mul continuous_const

theorem avgZ_mono {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ closure (openSimplex D.L τ)) {i j : ℕ} (hij : i ≤ j) (hj : j < D.l τ) :
    D.avgZ τ i x ≤ D.avgZ τ j x := by
  unfold avgZ
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ positiveCoordinates x.1
  · exact mul_le_mul_of_nonneg_left (D.Z_mono_closure hτ (vertexPoint_mem_closure D.L hτ
      (closure_openSimplex_subset D.L τ hx hv)) hij hj) (x.2.1 v)
  · rw [eq_zero_of_notMem_positiveCoordinates x.2.1 hv, zero_mul, zero_mul]

theorem avgZ_strictMono {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ openSimplex D.L τ) {i j : ℕ} (hij : i < j) (hj : j < D.l τ) :
    D.avgZ τ i x < D.avgZ τ j x := by
  have hx' : positiveCoordinates x.1 = τ := hx
  obtain ⟨v, hvτ, hv⟩ := D.sep τ hτ ⟨i, hij.trans hj⟩ ⟨j, hj⟩ (by
    intro h
    exact absurd (Fin.mk.inj_iff.1 h) hij.ne)
  unfold avgZ
  apply Finset.sum_lt_sum
  · intro w _
    by_cases hw : w ∈ τ
    · exact mul_le_mul_of_nonneg_left (D.Z_mono_closure hτ (vertexPoint_mem_closure D.L hτ hw)
        hij.le hj) (x.2.1 w)
    · rw [eq_zero_of_notMem_positiveCoordinates x.2.1 (by rw [hx']; exact hw), zero_mul,
        zero_mul]
  · refine ⟨v, Finset.mem_univ _, ?_⟩
    have hxv : 0 < x.1 v := (mem_positiveCoordinates _ _).1 (by rw [hx']; exact hvτ)
    apply mul_lt_mul_of_pos_left _ hxv
    rw [D.Z_of_lt (hij.trans hj), D.Z_of_lt hj]
    exact lt_of_le_of_ne (by
      have := D.Z_mono_closure hτ (vertexPoint_mem_closure D.L hτ hvτ) hij.le hj
      rwa [D.Z_of_lt (hij.trans hj), D.Z_of_lt hj] at this) hv

/-- Over the closure of the open simplex of `τ`, two consecutive sections over `τ` whose
vertex averages agree at `x` agree at `x`. -/
theorem Z_eq_of_avgZ_eq {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ closure (openSimplex D.L τ)) {i : ℕ} (hi : i + 1 < D.l τ)
    (h : D.avgZ τ i x = D.avgZ τ (i + 1) x) : D.Z τ i x = D.Z τ (i + 1) x := by
  set ρ := positiveCoordinates x.1 with hρdef
  have hρτ : ρ ⊆ τ := closure_openSimplex_subset D.L τ hx
  have hρ : ρ ∈ D.L := x.2.2.2
  obtain ⟨κ, -, -, -, -, hκlt, hκ⟩ := D.exists_restrictMap hτ hρ hρτ
  have hterm : ∀ v ∈ ρ, D.Z τ i (vertexPoint D.L v) = D.Z τ (i + 1) (vertexPoint D.L v) := by
    have hle : ∀ v ∈ (Finset.univ : Finset (Fin m)),
        x.1 v * D.Z τ i (vertexPoint D.L v) ≤ x.1 v * D.Z τ (i + 1) (vertexPoint D.L v) := by
      intro v _
      by_cases hv : v ∈ ρ
      · exact mul_le_mul_of_nonneg_left (D.Z_mono_closure hτ (vertexPoint_mem_closure D.L hτ
          (hρτ hv)) (Nat.le_succ i) hi) (x.2.1 v)
      · rw [eq_zero_of_notMem_positiveCoordinates x.2.1 hv, zero_mul, zero_mul]
    have hall := (Finset.sum_eq_sum_iff_of_le hle).1 h
    intro v hv
    have hxv : 0 < x.1 v := (mem_positiveCoordinates _ _).1 hv
    exact mul_left_cancel₀ hxv.ne' (hall v (Finset.mem_univ _))
  have hκeq : κ i = κ (i + 1) := by
    by_contra hne
    obtain ⟨v, hvρ, hv⟩ := D.sep ρ hρ ⟨κ i, hκlt i (by omega)⟩ ⟨κ (i + 1), hκlt (i + 1) hi⟩
      (fun h => hne (Fin.mk.inj_iff.1 h))
    apply hv
    have hev := vertexPoint_mem_closure D.L hρ hvρ
    rw [← D.Z_of_lt (hκlt i (by omega)), ← D.Z_of_lt (hκlt (i + 1) hi), ← hκ i _ hev,
      ← hκ (i + 1) _ hev]
    exact hterm v hvρ
  have hxρ : x ∈ closure (openSimplex D.L ρ) := self_mem_closure_openSimplex D.L x
  rw [hκ i x hxρ, hκ (i + 1) x hxρ, hκeq]

/-- The interpolation over `τ` (`interp`) of the values `ζ τ i x` placed at the vertex
averages `avgZ τ i x`. On the open simplex of `τ` these nodes are strictly increasing
(`avgZ_strictMono`), so it is affine in `s` between consecutive nodes. -/
def interpOver (τ : Finset (Fin m)) (x : D.L.FiniteRealization) (s : ℝ) : ℝ :=
  interp (D.l τ) (fun i => D.avgZ τ i x) (fun i => D.Z τ i x) s

/-- The interpolation over the face whose open simplex contains `x`. -/
def sectionInterp (p : D.L.FiniteRealization × ℝ) : ℝ :=
  D.interpOver (positiveCoordinates p.1.1) p.1 p.2

/-- Over the closure of the open simplex of `τ`, the interpolation over `τ` is the
interpolation over the face whose open simplex contains the point. -/
theorem interpOver_eq {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {x : D.L.FiniteRealization}
    (hx : x ∈ closure (openSimplex D.L τ)) :
    D.interpOver τ x = D.interpOver (positiveCoordinates x.1) x := by
  set ρ := positiveCoordinates x.1 with hρdef
  have hρτ : ρ ⊆ τ := closure_openSimplex_subset D.L τ hx
  have hρ : ρ ∈ D.L := x.2.2.2
  obtain ⟨κ, hzero, h0, hstep, hlast, -, hκ⟩ := D.exists_restrictMap hτ hρ hρτ
  have hxρ : x ∈ closure (openSimplex D.L ρ) := self_mem_closure_openSimplex D.L x
  unfold interpOver
  apply interp_reindex h0 hstep hlast
  · intro i _
    unfold avgZ
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ ρ
    · rw [hκ i _ (vertexPoint_mem_closure D.L hρ hv)]
    · rw [eq_zero_of_notMem_positiveCoordinates x.2.1 hv, zero_mul, zero_mul]
  · intro i _
    exact hκ i x hxρ
  · rw [hκ 0 x hxρ, h0]

theorem continuousOn_interpOver {τ : Finset (Fin m)} (hτ : τ ∈ D.L) :
    ContinuousOn (fun p : D.L.FiniteRealization × ℝ => D.interpOver τ p.1 p.2)
      (closure (openSimplex D.L τ) ×ˢ Set.univ) :=
  continuousOn_interp (fun i => (D.continuous_avgZ τ i).continuousOn)
    (fun i => D.continuousOn_Z hτ i) fun _ hx _ hi h => D.Z_eq_of_avgZ_eq hτ hx hi h

theorem continuous_sectionInterp : Continuous D.sectionInterp := by
  let f : {τ : Finset (Fin m) // τ ∈ D.L} → Set (D.L.FiniteRealization × ℝ) :=
    fun τ => closure (openSimplex D.L τ.1) ×ˢ Set.univ
  apply (locallyFinite_of_finite f).continuous
  · apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.2 ⟨⟨positiveCoordinates p.1.1, p.1.2.2.2⟩,
      self_mem_closure_openSimplex D.L p.1, Set.mem_univ _⟩
  · intro τ
    exact isClosed_closure.prod isClosed_univ
  · intro τ
    refine (D.continuousOn_interpOver τ.2).congr fun p hp => ?_
    simp only [sectionInterp]
    rw [D.interpOver_eq τ.2 hp.1]

theorem sectionInterp_eq {ρ : Finset (Fin m)} {x : D.L.FiniteRealization}
    (hx : x ∈ openSimplex D.L ρ) (s : ℝ) : D.sectionInterp (x, s) = D.interpOver ρ x s := by
  have hx' : positiveCoordinates x.1 = ρ := hx
  simp only [sectionInterp, hx']

end SectionData

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
