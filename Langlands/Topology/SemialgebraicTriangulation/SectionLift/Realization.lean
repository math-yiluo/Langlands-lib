import Langlands.Topology.FiniteSimplicialOpenStars
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! # Open simplices, compactness and relabelling of finite barycentric realizations

For a finite abstract simplicial complex `K` on a finite vertex type, this file collects
facts about the barycentric realization `K.FiniteRealization`: the vertex points, the open
simplex of a face (the points whose nonzero coordinates are exactly the vertices of the
face), its closure (the points whose nonzero coordinates lie in the face), its
preconnectedness, compactness of the realization, and the relabelling of a downward closed
family of faces on an arbitrary finite vertex type as a complex on a finite ordinal. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.SectionLift

open AbstractSimplicialComplex Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem positiveCoordinates_nonempty_of {x : V → ℝ} (hn : ∀ v, 0 ≤ x v)
    (hs : ∑ v, x v = 1) : (positiveCoordinates x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hz : ∀ v, x v = 0 := fun v => le_antisymm (not_lt.mp fun hp => by
    have hv : v ∈ positiveCoordinates x := (mem_positiveCoordinates x v).2 hp
    rw [h] at hv
    exact Finset.notMem_empty v hv) (hn v)
  simp [hz] at hs

omit [DecidableEq V] in
theorem eq_zero_of_notMem_positiveCoordinates {x : V → ℝ} (hn : ∀ v, 0 ≤ x v) {v : V}
    (hv : v ∉ positiveCoordinates x) : x v = 0 :=
  le_antisymm (not_lt.mp fun hp => hv ((mem_positiveCoordinates x v).2 hp)) (hn v)

omit [DecidableEq V] in
theorem mem_realizationSet_of_subset (K : AbstractSimplicialComplex V) {x : V → ℝ}
    (hn : ∀ v, 0 ≤ x v) (hs : ∑ v, x v = 1) {σ : Finset V} (hσ : σ ∈ K)
    (hx : positiveCoordinates x ⊆ σ) : x ∈ realizationSet K :=
  ⟨hn, hs, K.isRelLowerSet_faces.mem_of_le hσ hx (positiveCoordinates_nonempty_of hn hs)⟩

/-- The open simplex of a finite set `τ` of vertices: the points of the realization whose
nonzero barycentric coordinates are exactly the vertices of `τ`. -/
def openSimplex (K : AbstractSimplicialComplex V) (τ : Finset V) : Set K.FiniteRealization :=
  {x | positiveCoordinates x.1 = τ}

theorem positiveCoordinates_single (v : V) :
    positiveCoordinates (Pi.single v (1 : ℝ)) = {v} := by
  ext w
  rw [mem_positiveCoordinates, Finset.mem_singleton]
  by_cases h : w = v
  · subst h
    simp
  · simp [h]

/-- The vertex point of `v`: barycentric coordinate `1` at `v`. -/
def vertexPoint (K : AbstractSimplicialComplex V) (v : V) : K.FiniteRealization :=
  ⟨Pi.single v 1, fun w => by
    by_cases h : w = v
    · subst h
      simp
    · simp [h], by simp, by rw [positiveCoordinates_single]; exact K.singleton_mem v⟩

@[simp] theorem vertexPoint_val (K : AbstractSimplicialComplex V) (v : V) :
    (vertexPoint K v).1 = Pi.single v 1 := rfl

theorem vertexPoint_mem_openSimplex (K : AbstractSimplicialComplex V) (v : V) :
    vertexPoint K v ∈ openSimplex K {v} :=
  positiveCoordinates_single v

/-- The barycenter of a nonempty finite set of vertices. -/
def baryVec (τ : Finset V) (v : V) : ℝ := if v ∈ τ then (τ.card : ℝ)⁻¹ else 0

omit [Fintype V] in
theorem baryVec_nonneg (τ : Finset V) (v : V) : 0 ≤ baryVec τ v := by
  unfold baryVec
  split_ifs <;> positivity

theorem sum_baryVec {τ : Finset V} (hτ : τ.Nonempty) : ∑ v, baryVec τ v = 1 := by
  have hcard : (0 : ℝ) < τ.card := by exact_mod_cast hτ.card_pos
  unfold baryVec
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard.ne'

omit [Fintype V] in
theorem baryVec_pos {τ : Finset V} (hτ : τ.Nonempty) {v : V} (hv : v ∈ τ) :
    0 < baryVec τ v := by
  have hcard : (0 : ℝ) < τ.card := by exact_mod_cast hτ.card_pos
  simp only [baryVec, ite_eq_left hv]
  positivity

/-- Points on the segment from a point with support in `τ` to the barycenter of `τ`,
other than the starting point, lie in the open simplex of `τ`. -/
theorem segment_mem_openSimplex (K : AbstractSimplicialComplex V) {τ : Finset V}
    (hτ : τ ∈ K) (x : K.FiniteRealization) (hx : positiveCoordinates x.1 ⊆ τ) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) • x.1 + s • baryVec τ ∈ realizationSet K ∧
      positiveCoordinates ((1 - s) • x.1 + s • baryVec τ) = τ := by
  have hne : τ.Nonempty := (K.isRelLowerSet_faces hτ).1
  have hpc : positiveCoordinates ((1 - s) • x.1 + s • baryVec τ) = τ := by
    ext v
    rw [mem_positiveCoordinates]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      by_contra hv
      have hxv : x.1 v = 0 :=
        eq_zero_of_notMem_positiveCoordinates x.2.1 fun h' => hv (hx h')
      simp [hxv, baryVec, hv] at h
    · intro hv
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (x.2.1 v))
        (mul_pos hs0 (baryVec_pos hne hv))
  refine ⟨⟨fun v => ?_, ?_, ?_⟩, hpc⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (x.2.1 v)) (mul_nonneg hs0.le (baryVec_nonneg τ v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.2.2.1, sum_baryVec hne]
    ring
  · rw [hpc]
    exact hτ

theorem openSimplex_nonempty (K : AbstractSimplicialComplex V) {τ : Finset V} (hτ : τ ∈ K) :
    (openSimplex K τ).Nonempty := by
  have hne : τ.Nonempty := (K.isRelLowerSet_faces hτ).1
  obtain ⟨v, hv⟩ := hne
  have hsub : positiveCoordinates (vertexPoint K v).1 ⊆ τ := by
    rw [vertexPoint_val, positiveCoordinates_single]
    exact Finset.singleton_subset_iff.2 hv
  obtain ⟨h1, h2⟩ := segment_mem_openSimplex K hτ (vertexPoint K v) hsub one_pos le_rfl
  exact ⟨⟨_, h1⟩, h2⟩

theorem isPreconnected_openSimplex (K : AbstractSimplicialComplex V) (τ : Finset V) :
    IsPreconnected (openSimplex K τ) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  apply Convex.isPreconnected
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hx : positiveCoordinates x.1 = τ := hx
  have hy : positiveCoordinates y.1 = τ := hy
  have hpc : positiveCoordinates (a • x.1 + b • y.1) = τ := by
    ext v
    rw [mem_positiveCoordinates]
    have hxv := x.2.1 v
    have hyv := y.2.1 v
    have hx' : 0 < x.1 v ↔ v ∈ τ := by rw [← hx, mem_positiveCoordinates]
    have hy' : 0 < y.1 v ↔ v ∈ τ := by rw [← hy, mem_positiveCoordinates]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h
      by_contra hv
      have h1 : x.1 v = 0 := le_antisymm (not_lt.mp (mt hx'.mp hv)) hxv
      have h2 : y.1 v = 0 := le_antisymm (not_lt.mp (mt hy'.mp hv)) hyv
      rw [h1, h2] at h
      simp at h
    · intro hv
      have h1 := hx'.mpr hv
      have h2 := hy'.mpr hv
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this
        simpa using h2
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb hyv)
  refine ⟨⟨a • x.1 + b • y.1, fun v => ?_, ?_, ?_⟩, hpc, rfl⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (x.2.1 v)) (mul_nonneg hb (y.2.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.2.2.1, y.2.2.1]
    linarith
  · rw [hpc, ← hx]
    exact x.2.2.2

/-- A point whose nonzero coordinates lie in a face `τ` is in the closure of the open
simplex of `τ`. -/
theorem mem_closure_openSimplex (K : AbstractSimplicialComplex V) {τ : Finset V} (hτ : τ ∈ K)
    (x : K.FiniteRealization) (hx : positiveCoordinates x.1 ⊆ τ) :
    x ∈ closure (openSimplex K τ) := by
  have hs : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
  let f : ℕ → K.FiniteRealization := fun k =>
    ⟨(1 - 1 / ((k : ℝ) + 1)) • x.1 + (1 / ((k : ℝ) + 1)) • baryVec τ,
      (segment_mem_openSimplex K hτ x hx (hs k).1 (hs k).2).1⟩
  apply mem_closure_of_tendsto (f := f) (b := Filter.atTop)
  · rw [tendsto_subtype_rng]
    have hcont : Continuous fun s : ℝ => (1 - s) • x.1 + s • baryVec τ := by fun_prop
    have h0 := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [f, Function.comp_def] using h0
  · exact Filter.Eventually.of_forall fun k =>
      (segment_mem_openSimplex K hτ x hx (hs k).1 (hs k).2).2

/-- The closure of the open simplex of `τ` consists of points whose nonzero coordinates
lie in `τ`. -/
theorem closure_openSimplex_subset (K : AbstractSimplicialComplex V) (τ : Finset V) :
    closure (openSimplex K τ) ⊆ {x | positiveCoordinates x.1 ⊆ τ} := by
  have hc : IsClosed {x : K.FiniteRealization | ∀ v, v ∉ τ → x.1 v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hsub : openSimplex K τ ⊆ {x : K.FiniteRealization | ∀ v, v ∉ τ → x.1 v = 0} :=
    fun y hy v hv => eq_zero_of_notMem_positiveCoordinates y.2.1
      (by rw [show positiveCoordinates y.1 = τ from hy]; exact hv)
  intro x hx
  have hmin := closure_minimal hsub hc hx
  intro v hv
  by_contra h
  rw [mem_positiveCoordinates] at hv
  have h0 : x.1 v = 0 := hmin v h
  linarith

theorem mem_closure_openSimplex_iff (K : AbstractSimplicialComplex V) {τ : Finset V}
    (hτ : τ ∈ K) (x : K.FiniteRealization) :
    x ∈ closure (openSimplex K τ) ↔ positiveCoordinates x.1 ⊆ τ :=
  ⟨fun h => closure_openSimplex_subset K τ h, mem_closure_openSimplex K hτ x⟩

omit [DecidableEq V] in
theorem self_mem_closure_openSimplex (K : AbstractSimplicialComplex V)
    (x : K.FiniteRealization) : x ∈ closure (openSimplex K (positiveCoordinates x.1)) :=
  subset_closure rfl

theorem vertexPoint_mem_closure (K : AbstractSimplicialComplex V) {τ : Finset V} (hτ : τ ∈ K)
    {v : V} (hv : v ∈ τ) : vertexPoint K v ∈ closure (openSimplex K τ) := by
  apply mem_closure_openSimplex K hτ
  rw [vertexPoint_val, positiveCoordinates_single]
  exact Finset.singleton_subset_iff.2 hv

theorem closure_openSimplex_mono (K : AbstractSimplicialComplex V) {ρ τ : Finset V}
    (hτ : τ ∈ K) (hρτ : ρ ⊆ τ) : closure (openSimplex K ρ) ⊆ closure (openSimplex K τ) :=
  fun x hx => mem_closure_openSimplex K hτ x ((closure_openSimplex_subset K ρ hx).trans hρτ)

theorem isClosed_realizationSet (K : AbstractSimplicialComplex V) :
    IsClosed (realizationSet K) := by
  have heq : realizationSet K = ({x : V → ℝ | ∀ v, 0 ≤ x v} ∩ {x | ∑ v, x v = 1}) ∩
      ⋃ σ ∈ {σ : Finset V | σ ∈ K}, {x : V → ℝ | ∀ v, v ∉ σ → x v = 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hx.1, hx.2.1⟩, Set.mem_biUnion hx.2.2 ?_⟩
      intro v hv
      exact eq_zero_of_notMem_positiveCoordinates hx.1 hv
    · rintro ⟨⟨hn, hs⟩, hU⟩
      obtain ⟨σ, hσ, hx⟩ := Set.mem_iUnion₂.1 hU
      refine mem_realizationSet_of_subset K hn hs hσ ?_
      intro v hv
      by_contra h
      rw [mem_positiveCoordinates, hx v h] at hv
      exact lt_irrefl _ hv
  rw [heq]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
  · refine (Set.toFinite _).isClosed_biUnion fun σ _ => ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const

theorem isCompact_realizationSet (K : AbstractSimplicialComplex V) :
    IsCompact (realizationSet K) := by
  have hsub : realizationSet K ⊆ Set.Icc 0 1 := fun x hx => ⟨fun v => hx.1 v, fun v => by
    have h := Finset.single_le_sum (fun w _ => hx.1 w) (Finset.mem_univ v)
    rw [hx.2.1] at h
    exact h⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_realizationSet K) hsub

instance compactSpace_finiteRealization (K : AbstractSimplicialComplex V) :
    CompactSpace K.FiniteRealization :=
  isCompact_iff_compactSpace.mp (isCompact_realizationSet K)

/-! ### Relabelling a family of faces by a finite ordinal -/

section Relabel

variable {W : Type*} [Fintype W] [DecidableEq W] {N : ℕ}

/-- The coordinates on `W` of a point with coordinates on `Fin N`, transported along a
map `ι : Fin N → W` (coordinates outside the range of `ι` are `0`). -/
def pushVertices (ι : Fin N → W) (y : Fin N → ℝ) (w : W) : ℝ :=
  ∑ i, (if ι i = w then (1 : ℝ) else 0) * y i

omit [Fintype W] in
theorem pushVertices_apply_self {ι : Fin N → W} (hι : Function.Injective ι) (y : Fin N → ℝ)
    (i : Fin N) : pushVertices ι y (ι i) = y i := by
  unfold pushVertices
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (hι h)), zero_mul]
  · simp

omit [Fintype W] in
theorem pushVertices_apply_of_forall_ne {ι : Fin N → W} (y : Fin N → ℝ) {w : W}
    (hw : ∀ i, ι i ≠ w) : pushVertices ι y w = 0 := by
  unfold pushVertices
  exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hw i), zero_mul]

theorem sum_pushVertices (ι : Fin N → W) (y : Fin N → ℝ) :
    ∑ w, pushVertices ι y w = ∑ i, y i := by
  unfold pushVertices
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  simp

omit [Fintype W] in
theorem continuous_pushVertices (ι : Fin N → W) : Continuous (pushVertices ι) := by
  unfold pushVertices
  fun_prop

theorem positiveCoordinates_pushVertices {ι : Fin N → W} (hι : Function.Injective ι)
    (y : Fin N → ℝ) :
    positiveCoordinates (pushVertices ι y) = (positiveCoordinates y).image ι := by
  ext w
  rw [mem_positiveCoordinates, Finset.mem_image]
  by_cases hw : ∃ i, ι i = w
  · obtain ⟨i, rfl⟩ := hw
    rw [pushVertices_apply_self hι]
    constructor
    · intro h
      exact ⟨i, (mem_positiveCoordinates y i).2 h, rfl⟩
    · rintro ⟨j, hj, hji⟩
      rw [← hι hji]
      exact (mem_positiveCoordinates y j).1 hj
  · push Not at hw
    rw [pushVertices_apply_of_forall_ne y hw]
    constructor
    · intro h
      exact absurd h (lt_irrefl 0)
    · rintro ⟨j, -, hj⟩
      exact absurd hj (hw j)

/-- A downward closed family `F` of nonempty finite sets of vertices of a finite type `W` is,
after relabelling the vertices `w` with `{w} ∈ F` by a finite ordinal, the family of faces of
a finite abstract simplicial complex; its realization maps continuously and injectively
onto the points of `W → ℝ` with nonnegative coordinates of sum `1` and support in `F`, and
the support of the image of a point depends only on the support of the point. -/
theorem exists_relabel (F : Set (Finset W))
    (hF : ∀ σ ∈ F, ∀ σ', σ' ⊆ σ → σ'.Nonempty → σ' ∈ F) (hFne : ∀ σ ∈ F, σ.Nonempty) :
    ∃ (N : ℕ) (K : AbstractSimplicialComplex (Fin N)) (g : K.FiniteRealization → (W → ℝ)),
      Continuous g ∧ Function.Injective g ∧
      (∀ y, (∀ w, 0 ≤ g y w) ∧ ∑ w, g y w = 1 ∧ positiveCoordinates (g y) ∈ F) ∧
      (∀ μ : W → ℝ, (∀ w, 0 ≤ μ w) → ∑ w, μ w = 1 → positiveCoordinates μ ∈ F →
        ∃ y, g y = μ) ∧
      (∀ y y' : K.FiniteRealization, positiveCoordinates y.1 = positiveCoordinates y'.1 →
        positiveCoordinates (g y) = positiveCoordinates (g y')) := by
  classical
  let W' := {w : W // {w} ∈ F}
  let e : Fin (Fintype.card W') ≃ W' := (Fintype.equivFin W').symm
  let ι : Fin (Fintype.card W') → W := fun i => (e i).1
  have hι : Function.Injective ι := fun i j h => e.injective (Subtype.ext h)
  let K : AbstractSimplicialComplex (Fin (Fintype.card W')) :=
    { faces := {σ | σ.image ι ∈ F}
      isRelLowerSet_faces := fun σ hσ =>
        ⟨Finset.image_nonempty.mp (hFne _ hσ), fun b hb hbne =>
          hF _ hσ _ (Finset.image_subset_image hb) (hbne.image ι)⟩
      singleton_mem := fun i => by
        change ({i} : Finset _).image ι ∈ F
        rw [Finset.image_singleton]
        exact (e i).2 }
  refine ⟨Fintype.card W', K, fun y => pushVertices ι y.1,
    (continuous_pushVertices ι).comp continuous_subtype_val, ?_, ?_, ?_, ?_⟩
  · intro y y' h
    apply Subtype.ext
    funext i
    have := congrFun h (ι i)
    simp only at this
    rwa [pushVertices_apply_self hι, pushVertices_apply_self hι] at this
  · intro y
    refine ⟨fun w => ?_, ?_, ?_⟩
    · unfold pushVertices
      exact Finset.sum_nonneg fun i _ => mul_nonneg (by split_ifs <;> norm_num) (y.2.1 i)
    · rw [sum_pushVertices]
      exact y.2.2.1
    · rw [positiveCoordinates_pushVertices hι]
      exact y.2.2.2
  · intro μ hn hs hμ
    have hrange : ∀ w, ¬ (∃ i, ι i = w) → μ w = 0 := by
      intro w hw
      apply eq_zero_of_notMem_positiveCoordinates hn
      intro hwμ
      apply hw
      have hw1 : ({w} : Finset W) ∈ F :=
        hF _ hμ _ (Finset.singleton_subset_iff.2 hwμ) (Finset.singleton_nonempty w)
      exact ⟨e.symm ⟨w, hw1⟩, by simp [ι]⟩
    have hpush : pushVertices ι (fun i => μ (ι i)) = μ := by
      funext w
      by_cases hw : ∃ i, ι i = w
      · obtain ⟨i, rfl⟩ := hw
        exact pushVertices_apply_self hι _ i
      · push Not at hw
        rw [pushVertices_apply_of_forall_ne _ hw, hrange w (by push Not; exact hw)]
    refine ⟨⟨fun i => μ (ι i), fun i => hn _, ?_, ?_⟩, hpush⟩
    · rw [← sum_pushVertices ι, hpush, hs]
    · change (positiveCoordinates fun i => μ (ι i)).image ι ∈ F
      rw [← positiveCoordinates_pushVertices hι, hpush]
      exact hμ
  · intro y y' h
    simp only
    rw [positiveCoordinates_pushVertices hι, positiveCoordinates_pushVertices hι, h]

end Relabel

end Langlands.Topology.SemialgebraicTriangulation.SectionLift
