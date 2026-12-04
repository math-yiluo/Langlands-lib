import Langlands.Topology.SemialgebraicTriangulation.SectionLift.Sections

/-! # The lifted complex over ordered sections

For section data `D` over a finite abstract simplicial complex `L` on `Fin m`, this file
builds a finite abstract simplicial complex `D.liftComplex` whose vertices are the pairs
`⟨v, r⟩` of a vertex `v` of `L` and an index `r` of a section over the face `{v}`; such a
pair stands for the point of `|L| × ℝ` above the vertex point `e_v` at the height
`D.ht ⟨v, r⟩` of that section. Its faces are the nonempty subsets of the staircase sets
`D.gen τ j k c`: over the vertices `v ∈ τ`, take the height of the `j`-th section over `τ`
when `v ≤ c` and the height of the `k`-th section when `c ≤ v`, where `k = j` or
`k = j + 1`. These are the simplices of the standard triangulation of the prism between two
consecutive sections over a face.

The map `D.liftMap` sends a point `μ` of the realization of the lifted complex to
`(x, Ψ(x, s))`, where `x = D.proj μ` adds up the coordinates over each vertex of `L`,
`s = D.meanHt μ` is the weighted mean height, and `Ψ = D.sectionInterp` is the continuous
interpolation of `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Sections`.

The main results are:

* `SectionData.continuous_liftMap`: the map is continuous;
* `SectionData.exists_gen_of_mem`: the support of a point lies in a staircase set over the
  face `ρ` whose open simplex contains its projection;
* `SectionData.sign_liftMap_eq`: on each open simplex of the lifted complex, the projection
  lies in one open simplex `O ρ` of `L`, and the signs of the height above each section over
  `ρ` are constant. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open AbstractSimplicialComplex Finset

namespace SectionData

variable {m : ℕ} (D : SectionData m)

/-- The vertices of the lifted complex: a vertex `v` of `L` together with an index of a
section over `{v}`. -/
abbrev LiftVertex : Type := Σ v : Fin m, Fin (D.l {v})

/-- The height of the lifted vertex `⟨v, r⟩`: the value of the `r`-th section over `{v}` at
the vertex point of `v`. -/
def ht (w : D.LiftVertex) : ℝ := D.ζ {w.1} w.2 (vertexPoint D.L w.1)

theorem ht_strictMono (v : Fin m) : StrictMono fun r : Fin (D.l {v}) => D.ht ⟨v, r⟩ :=
  D.mono {v} (D.L.singleton_mem v) _ (vertexPoint_mem_openSimplex D.L v)

theorem ht_injective (v : Fin m) : Function.Injective fun r : Fin (D.l {v}) => D.ht ⟨v, r⟩ :=
  (D.ht_strictMono v).injective

/-- The value of the `i`-th section over `τ` at the vertex point of `v`. -/
def vertexZ (τ : Finset (Fin m)) (i : ℕ) (v : Fin m) : ℝ := D.Z τ i (vertexPoint D.L v)

theorem vertexZ_mono {τ : Finset (Fin m)} (hτ : τ ∈ D.L) {v : Fin m} (hv : v ∈ τ) {i j : ℕ}
    (hij : i ≤ j) (hj : j < D.l τ) : D.vertexZ τ i v ≤ D.vertexZ τ j v :=
  D.Z_mono_closure hτ (vertexPoint_mem_closure D.L hτ hv) hij hj

/-- At a vertex `v` of a face `ρ`, the sections over `ρ` take the heights of the sections
over `{v}`, through an index map moving by steps `0` or `1`. -/
theorem exists_row_index {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {v : Fin m} (hv : v ∈ ρ) :
    ∃ κ : ℕ → ℕ, (∀ i, i + 1 < D.l ρ → κ (i + 1) = κ i ∨ κ (i + 1) = κ i + 1) ∧
      ∀ i, i < D.l ρ → ∃ h : κ i < D.l {v}, D.vertexZ ρ i v = D.ht ⟨v, ⟨κ i, h⟩⟩ := by
  obtain ⟨κ, -, -, hstep, -, hlt, hZ⟩ :=
    D.exists_restrictMap hρ (D.L.singleton_mem v) (Finset.singleton_subset_iff.2 hv)
  refine ⟨κ, hstep, fun i hi => ⟨hlt i hi, ?_⟩⟩
  unfold vertexZ ht
  rw [hZ i _ (vertexPoint_mem_closure D.L (D.L.singleton_mem v) (Finset.mem_singleton_self v)),
    D.Z_of_lt (hlt i hi)]

theorem exists_row {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {v : Fin m} (hv : v ∈ ρ) {i : ℕ}
    (hi : i < D.l ρ) : ∃ r : Fin (D.l {v}), D.ht ⟨v, r⟩ = D.vertexZ ρ i v := by
  obtain ⟨κ, -, hκ⟩ := D.exists_row_index hρ hv
  obtain ⟨h, he⟩ := hκ i hi
  exact ⟨⟨κ i, h⟩, he.symm⟩

/-- No height over `v` lies strictly between two consecutive sections over a face
containing `v`. -/
theorem ht_le_or_le {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {v : Fin m} (hv : v ∈ ρ) {i : ℕ}
    (hi : i + 1 < D.l ρ) (r : Fin (D.l {v})) :
    D.ht ⟨v, r⟩ ≤ D.vertexZ ρ i v ∨ D.vertexZ ρ (i + 1) v ≤ D.ht ⟨v, r⟩ := by
  obtain ⟨κ, hstep, hκ⟩ := D.exists_row_index hρ hv
  obtain ⟨h0, he0⟩ := hκ i (by omega)
  obtain ⟨h1, he1⟩ := hκ (i + 1) hi
  rw [he0, he1]
  rcases le_or_gt r.1 (κ i) with h | h
  · exact Or.inl ((D.ht_strictMono v).monotone (show r ≤ ⟨κ i, h0⟩ from h))
  · refine Or.inr ((D.ht_strictMono v).monotone (show (⟨κ (i + 1), h1⟩ : Fin _) ≤ r from ?_))
    change κ (i + 1) ≤ r.1
    rcases hstep i hi with h' | h' <;> omega

/-- The staircase set over `τ` with lower index `j`, upper index `k` and cut `c`: the
lifted vertices over `v ∈ τ` at the height of the `j`-th section over `τ` when `v ≤ c` and
at the height of the `k`-th section when `c ≤ v`. -/
def gen (τ : Finset (Fin m)) (j k c : ℕ) : Finset D.LiftVertex :=
  univ.filter fun w => w.1 ∈ τ ∧ ((w.1.1 ≤ c ∧ D.ht w = D.vertexZ τ j w.1) ∨
    (c ≤ w.1.1 ∧ D.ht w = D.vertexZ τ k w.1))

theorem mem_gen {τ : Finset (Fin m)} {j k c : ℕ} {w : D.LiftVertex} :
    w ∈ D.gen τ j k c ↔ w.1 ∈ τ ∧ ((w.1.1 ≤ c ∧ D.ht w = D.vertexZ τ j w.1) ∨
      (c ≤ w.1.1 ∧ D.ht w = D.vertexZ τ k w.1)) := by
  simp [gen]

/-- The lifted complex: the nonempty subsets of the staircase sets over the faces of `L`
between a section and itself or the next section. -/
def liftComplex : AbstractSimplicialComplex D.LiftVertex where
  faces := {σ | σ.Nonempty ∧ ∃ τ ∈ D.L, ∃ j k c : ℕ, j < D.l τ ∧ k < D.l τ ∧
    (k = j ∨ k = j + 1) ∧ σ ⊆ D.gen τ j k c}
  isRelLowerSet_faces := fun σ hσ => ⟨hσ.1, fun σ' hσ' hne => by
    obtain ⟨-, τ, hτ, j, k, c, hj, hk, hjk, hsub⟩ := hσ
    exact ⟨hne, τ, hτ, j, k, c, hj, hk, hjk, hσ'.trans hsub⟩⟩
  singleton_mem w := by
    refine ⟨Finset.singleton_nonempty w, {w.1}, D.L.singleton_mem w.1, w.2, w.2, w.1.1,
      w.2.2, w.2.2, Or.inl rfl, ?_⟩
    rw [Finset.singleton_subset_iff, mem_gen]
    refine ⟨Finset.mem_singleton_self _, Or.inl ⟨le_rfl, ?_⟩⟩
    unfold ht vertexZ
    rw [D.Z_of_lt w.2.2]

/-! ### The projection and the mean height -/

/-- The coordinates over each vertex of `L` added up. -/
def projVec (μ : D.LiftVertex → ℝ) (v : Fin m) : ℝ := ∑ r : Fin (D.l {v}), μ ⟨v, r⟩

/-- The weighted mean of the heights. -/
def meanHt (μ : D.LiftVertex → ℝ) : ℝ := ∑ w, μ w * D.ht w

/-- The weighted mean of the heights over the vertex `v` of `L`. -/
def colMean (μ : D.LiftVertex → ℝ) (v : Fin m) : ℝ :=
  ∑ r : Fin (D.l {v}), μ ⟨v, r⟩ * D.ht ⟨v, r⟩

theorem sum_projVec (μ : D.LiftVertex → ℝ) : ∑ v, D.projVec μ v = ∑ w, μ w :=
  (Fintype.sum_sigma μ).symm

theorem sum_colMean (μ : D.LiftVertex → ℝ) : ∑ v, D.colMean μ v = D.meanHt μ :=
  (Fintype.sum_sigma fun w => μ w * D.ht w).symm

theorem projVec_nonneg {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) (v : Fin m) :
    0 ≤ D.projVec μ v :=
  Finset.sum_nonneg fun _ _ => hμ _

theorem positiveCoordinates_projVec {μ : D.LiftVertex → ℝ} (hμ : ∀ w, 0 ≤ μ w) :
    positiveCoordinates (D.projVec μ) = (positiveCoordinates μ).image Sigma.fst := by
  ext v
  rw [mem_positiveCoordinates, Finset.mem_image]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : D.projVec μ v ≤ 0 := Finset.sum_nonpos fun r _ => by
      by_contra hr
      exact hne ⟨v, r⟩ ((mem_positiveCoordinates _ _).2 (not_le.1 hr)) rfl
    linarith
  · rintro ⟨w, hw, rfl⟩
    exact Finset.sum_pos' (fun r _ => hμ _)
      ⟨w.2, Finset.mem_univ _, (mem_positiveCoordinates _ _).1 hw⟩

/-- The projection of a point of the lifted complex to the realization of `L`. -/
def proj (μ : D.liftComplex.FiniteRealization) : D.L.FiniteRealization :=
  ⟨D.projVec μ.1, by
    obtain ⟨-, τ, hτ, j, k, c, -, -, -, hsub⟩ := μ.2.2.2
    refine mem_realizationSet_of_subset D.L (D.projVec_nonneg μ.2.1)
      (by rw [D.sum_projVec]; exact μ.2.2.1) hτ ?_
    rw [D.positiveCoordinates_projVec μ.2.1]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact (D.mem_gen.1 (hsub hw)).1⟩

@[simp] theorem proj_val (μ : D.liftComplex.FiniteRealization) :
    (D.proj μ).1 = D.projVec μ.1 := rfl

/-- The map from the realization of the lifted complex to `|L| × ℝ`. -/
def liftMap (μ : D.liftComplex.FiniteRealization) : D.L.FiniteRealization × ℝ :=
  (D.proj μ, D.sectionInterp (D.proj μ, D.meanHt μ.1))

theorem continuous_proj : Continuous D.proj := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun μ : D.liftComplex.FiniteRealization => D.projVec μ.1
  exact continuous_pi fun v => continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).comp continuous_subtype_val

theorem continuous_meanHt :
    Continuous fun μ : D.liftComplex.FiniteRealization => D.meanHt μ.1 :=
  continuous_finsetSum _ fun w _ =>
    ((continuous_apply w).comp continuous_subtype_val).mul continuous_const

theorem continuous_liftMap : Continuous D.liftMap :=
  D.continuous_proj.prodMk
    (D.continuous_sectionInterp.comp (D.continuous_proj.prodMk D.continuous_meanHt))

/-! ### Normal form of the faces -/

/-- The support of a point of the lifted complex lies in a staircase set over the face `ρ`
of `L` whose open simplex contains the projection of the point. -/
theorem exists_gen_of_mem (μ : D.liftComplex.FiniteRealization) :
    ∃ j k c : ℕ, j < D.l (positiveCoordinates (D.projVec μ.1)) ∧
      k < D.l (positiveCoordinates (D.projVec μ.1)) ∧ (k = j ∨ k = j + 1) ∧
      positiveCoordinates μ.1 ⊆ D.gen (positiveCoordinates (D.projVec μ.1)) j k c := by
  set ρ := positiveCoordinates (D.projVec μ.1) with hρdef
  have hρ : ρ ∈ D.L := (D.proj μ).2.2.2
  obtain ⟨-, τ, hτ, j, k, c, hj, hk, hjk, hsub⟩ := μ.2.2.2
  have hρimg : ρ = (positiveCoordinates μ.1).image Sigma.fst :=
    D.positiveCoordinates_projVec μ.2.1
  have hρτ : ρ ⊆ τ := by
    intro v hv
    rw [hρimg] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact (D.mem_gen.1 (hsub hw)).1
  obtain ⟨κ, -, -, hstep, -, hlt, hZ⟩ := D.exists_restrictMap hτ hρ hρτ
  refine ⟨κ j, κ k, c, hlt j hj, hlt k hk, ?_, ?_⟩
  · rcases hjk with h | h
    · exact Or.inl (by rw [h])
    · subst h
      exact hstep j hk
  · intro w hw
    have hwρ : w.1 ∈ ρ := by
      rw [hρimg]
      exact Finset.mem_image_of_mem _ hw
    have hv := vertexPoint_mem_closure D.L hρ hwρ
    obtain ⟨-, h⟩ := D.mem_gen.1 (hsub hw)
    rw [D.mem_gen]
    refine ⟨hwρ, ?_⟩
    unfold vertexZ at h ⊢
    rwa [hZ j _ hv, hZ k _ hv] at h

/-! ### Signs over an open simplex of the lifted complex -/

/-- A sum `∑ μ w * d w` with nonnegative weights `μ` and with `d` nonnegative on the support
of `μ` has a sign that depends only on that support. -/
theorem sign_sum_mul_eq_of_nonneg {ι : Type*} [Fintype ι] {μ μ' d : ι → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w)
    (hs : positiveCoordinates μ = positiveCoordinates μ')
    (hd : ∀ w ∈ positiveCoordinates μ, 0 ≤ d w) :
    SignType.sign (∑ w, μ w * d w) = SignType.sign (∑ w, μ' w * d w) := by
  have hterm : ∀ ν : ι → ℝ, (∀ w, 0 ≤ ν w) → positiveCoordinates ν = positiveCoordinates μ →
      ∀ w, 0 ≤ ν w * d w := by
    intro ν hν hνs w
    by_cases hw : w ∈ positiveCoordinates ν
    · exact mul_nonneg (hν w) (hd w (hνs ▸ hw))
    · rw [eq_zero_of_notMem_positiveCoordinates hν hw, zero_mul]
  by_cases h : ∃ w ∈ positiveCoordinates μ, 0 < d w
  · obtain ⟨w, hw, hdw⟩ := h
    have hpos : ∀ ν : ι → ℝ, (∀ w, 0 ≤ ν w) → positiveCoordinates ν = positiveCoordinates μ →
        0 < ∑ w, ν w * d w := by
      intro ν hν hνs
      refine Finset.sum_pos' (fun w _ => hterm ν hν hνs w) ⟨w, Finset.mem_univ _, ?_⟩
      exact mul_pos ((mem_positiveCoordinates _ _).1 (hνs ▸ hw)) hdw
    rw [sign_pos (hpos μ hμ rfl), sign_pos (hpos μ' hμ' hs.symm)]
  · push Not at h
    have hzero : ∀ ν : ι → ℝ, (∀ w, 0 ≤ ν w) → positiveCoordinates ν = positiveCoordinates μ →
        ∑ w, ν w * d w = 0 := by
      intro ν hν hνs
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w ∈ positiveCoordinates ν
      · rw [le_antisymm (h w (hνs ▸ hw)) (hd w (hνs ▸ hw)), mul_zero]
      · rw [eq_zero_of_notMem_positiveCoordinates hν hw, zero_mul]
    rw [hzero μ hμ rfl, hzero μ' hμ' hs.symm]

theorem sign_sum_mul_eq_of_nonpos {ι : Type*} [Fintype ι] {μ μ' d : ι → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) (hμ' : ∀ w, 0 ≤ μ' w)
    (hs : positiveCoordinates μ = positiveCoordinates μ')
    (hd : ∀ w ∈ positiveCoordinates μ, d w ≤ 0) :
    SignType.sign (∑ w, μ w * d w) = SignType.sign (∑ w, μ' w * d w) := by
  have h := sign_sum_mul_eq_of_nonneg (d := fun w => -d w) hμ hμ' hs
    (fun w hw => neg_nonneg.2 (hd w hw))
  simp only [mul_neg, Finset.sum_neg_distrib, Left.sign_neg] at h
  exact neg_injective h

theorem meanHt_sub_avgZ (μ : D.liftComplex.FiniteRealization) (τ : Finset (Fin m)) (i : ℕ) :
    D.meanHt μ.1 - D.avgZ τ i (D.proj μ) = ∑ w, μ.1 w * (D.ht w - D.vertexZ τ i w.1) := by
  have h : D.avgZ τ i (D.proj μ) = ∑ w, μ.1 w * D.vertexZ τ i w.1 := by
    unfold avgZ
    rw [Fintype.sum_sigma (fun w => μ.1 w * D.vertexZ τ i w.1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [proj_val, projVec, Finset.sum_mul]
    rfl
  rw [h, meanHt, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- On the support of a point of a staircase set, the heights lie above the sections over
`ρ` of index at most `j`. -/
theorem vertexZ_le_ht {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {j k c : ℕ} (hjk : j ≤ k)
    (hk : k < D.l ρ) {w : D.LiftVertex} (hw : w ∈ D.gen ρ j k c) {i : ℕ} (hi : i ≤ j) :
    D.vertexZ ρ i w.1 ≤ D.ht w := by
  obtain ⟨hwρ, h | h⟩ := D.mem_gen.1 hw
  · rw [h.2]
    exact D.vertexZ_mono hρ hwρ hi (by omega)
  · rw [h.2]
    exact D.vertexZ_mono hρ hwρ (hi.trans hjk) hk

theorem ht_le_vertexZ {ρ : Finset (Fin m)} (hρ : ρ ∈ D.L) {j k c : ℕ} (hjk : j ≤ k)
    {w : D.LiftVertex} (hw : w ∈ D.gen ρ j k c) {i : ℕ} (hi : k ≤ i) (hil : i < D.l ρ) :
    D.ht w ≤ D.vertexZ ρ i w.1 := by
  obtain ⟨hwρ, h | h⟩ := D.mem_gen.1 hw
  · rw [h.2]
    exact D.vertexZ_mono hρ hwρ (hjk.trans hi) hil
  · rw [h.2]
    exact D.vertexZ_mono hρ hwρ hi hil

/-- The mean height of a point lies between the vertex averages of the first and the last
section over the face whose open simplex contains its projection. -/
theorem meanHt_mem_Icc (μ : D.liftComplex.FiniteRealization) :
    D.meanHt μ.1 ∈ Set.Icc (D.avgZ (positiveCoordinates (D.projVec μ.1)) 0 (D.proj μ))
      (D.avgZ (positiveCoordinates (D.projVec μ.1))
        (D.l (positiveCoordinates (D.projVec μ.1)) - 1) (D.proj μ)) := by
  obtain ⟨j, k, c, hj, hk, hjk, hsub⟩ := D.exists_gen_of_mem μ
  set ρ := positiveCoordinates (D.projVec μ.1) with hρdef
  have hρ : ρ ∈ D.L := (D.proj μ).2.2.2
  have hjk' : j ≤ k := by omega
  constructor
  · rw [← sub_nonneg, D.meanHt_sub_avgZ]
    refine Finset.sum_nonneg fun w _ => ?_
    by_cases hw : w ∈ positiveCoordinates μ.1
    · exact mul_nonneg (μ.2.1 w)
        (sub_nonneg.2 (D.vertexZ_le_ht hρ hjk' hk (hsub hw) (Nat.zero_le j)))
    · rw [eq_zero_of_notMem_positiveCoordinates μ.2.1 hw, zero_mul]
  · rw [← sub_nonpos, D.meanHt_sub_avgZ]
    refine Finset.sum_nonpos fun w _ => ?_
    by_cases hw : w ∈ positiveCoordinates μ.1
    · exact mul_nonpos_of_nonneg_of_nonpos (μ.2.1 w)
        (sub_nonpos.2 (D.ht_le_vertexZ hρ hjk' (hsub hw) (by omega) (by omega)))
    · rw [eq_zero_of_notMem_positiveCoordinates μ.2.1 hw, zero_mul]

/-- The height `Ψ(x, s)` above a section over `ρ` has the sign of `s` above the vertex
average of that section. -/
theorem sign_liftMap_sub (μ : D.liftComplex.FiniteRealization) {i : ℕ}
    (hi : i < D.l (positiveCoordinates (D.projVec μ.1))) :
    SignType.sign ((D.liftMap μ).2 - D.Z (positiveCoordinates (D.projVec μ.1)) i (D.proj μ)) =
      SignType.sign (D.meanHt μ.1 - D.avgZ (positiveCoordinates (D.projVec μ.1)) i (D.proj μ)) := by
  set ρ := positiveCoordinates (D.projVec μ.1) with hρdef
  have hρ : ρ ∈ D.L := (D.proj μ).2.2.2
  have hx : D.proj μ ∈ openSimplex D.L ρ := rfl
  simp only [liftMap]
  rw [D.sectionInterp_eq hx]
  exact sign_interp_sub (fun i j hij hj => D.avgZ_strictMono hρ hx hij hj)
    (fun i j hij hj => D.Z_strictMono hρ hx hij hj) (D.meanHt_mem_Icc μ) hi

/-- Over an open simplex of the lifted complex, the projection stays in one open simplex
`O ρ` of `L` and the signs of the height above the sections over `ρ` are constant. -/
theorem sign_liftMap_eq {μ μ' : D.liftComplex.FiniteRealization}
    (hs : positiveCoordinates μ.1 = positiveCoordinates μ'.1) :
    positiveCoordinates (D.projVec μ'.1) = positiveCoordinates (D.projVec μ.1) ∧
      ∀ i : Fin (D.l (positiveCoordinates (D.projVec μ.1))),
        SignType.sign ((D.liftMap μ).2 -
            D.ζ (positiveCoordinates (D.projVec μ.1)) i (D.liftMap μ).1) =
          SignType.sign ((D.liftMap μ').2 -
            D.ζ (positiveCoordinates (D.projVec μ.1)) i (D.liftMap μ').1) := by
  obtain ⟨j, k, c, hj, hk, hjk, hsub⟩ := D.exists_gen_of_mem μ
  set ρ := positiveCoordinates (D.projVec μ.1) with hρdef
  have hρ : ρ ∈ D.L := (D.proj μ).2.2.2
  have hρ' : positiveCoordinates (D.projVec μ'.1) = ρ := by
    rw [hρdef, D.positiveCoordinates_projVec μ.2.1, D.positiveCoordinates_projVec μ'.2.1, hs]
  refine ⟨hρ', fun i => ?_⟩
  have hjk' : j ≤ k := by omega
  have h1 := D.sign_liftMap_sub μ i.2
  have h2 := D.sign_liftMap_sub μ' (i := i.1) (by rw [hρ']; exact i.2)
  rw [hρ'] at h2
  have e1 : (D.liftMap μ).1 = D.proj μ := rfl
  have e2 : (D.liftMap μ').1 = D.proj μ' := rfl
  rw [e1, e2, ← D.Z_of_lt i.2, ← D.Z_of_lt i.2, h1, h2, D.meanHt_sub_avgZ, D.meanHt_sub_avgZ]
  rcases le_or_gt i.1 j with hij | hij
  · exact sign_sum_mul_eq_of_nonneg μ.2.1 μ'.2.1 hs fun w hw =>
      sub_nonneg.2 (D.vertexZ_le_ht hρ hjk' hk (hsub hw) hij)
  · exact sign_sum_mul_eq_of_nonpos μ.2.1 μ'.2.1 hs fun w hw =>
      sub_nonpos.2 (D.ht_le_vertexZ hρ hjk' (hsub hw) (by omega) i.2)

end SectionData

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
