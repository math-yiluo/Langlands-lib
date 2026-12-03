import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Sets.Opens

/-! # Open stars in a finite simplicial realization -/

noncomputable section

open scoped BigOperators
open TopologicalSpace Topology

set_option autoImplicit false

namespace AbstractSimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

/-- The nonzero barycentric coordinates of a nonnegative vector. -/
def positiveCoordinates (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 0 < x v

omit [DecidableEq V] in
@[simp] theorem mem_positiveCoordinates (x : V → ℝ) (v : V) :
    v ∈ positiveCoordinates x ↔ 0 < x v := by
  classical
  simp [positiveCoordinates]

/-- Barycentric coordinates for the geometric realization on this finite vertex set. -/
def realizationSet : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ positiveCoordinates x ∈ K}

/-- The geometric realization with its barycentric coordinate topology. -/
abbrev FiniteRealization : Type _ := realizationSet K

omit [DecidableEq V] in
private theorem positiveCoordinates_nonempty {x : V → ℝ} (hn : ∀ v, 0 ≤ x v)
    (hs : (∑ v, x v) = 1) : (positiveCoordinates x).Nonempty := by
  by_contra h
  have hz (v : V) : x v = 0 := le_antisymm
    (le_of_not_gt fun hp => h ⟨v, (mem_positiveCoordinates x v).2 hp⟩) (hn v)
  simp only [hz, Finset.sum_const_zero, zero_ne_one] at hs

/-- The open star of a vertex consists of the points whose coordinate at the vertex is positive. -/
def vertexOpenStar (v : V) : Opens (FiniteRealization K) where
  carrier := {x | 0 < x.1 v}
  is_open' := isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- The intersection of the open stars indexed by a finite set of vertices. -/
def openStarIntersection (s : Finset V) : Opens (FiniteRealization K) where
  carrier := {x | ∀ v ∈ s, 0 < x.1 v}
  is_open' := by
    have he : {x : FiniteRealization K | ∀ v ∈ s, 0 < x.1 v} =
        ⋂ v ∈ s, (vertexOpenStar K v : Set (FiniteRealization K)) := by
      ext x
      simp [vertexOpenStar]
    rw [he]
    exact isOpen_biInter_finset fun v _ => (vertexOpenStar K v).isOpen

omit [DecidableEq V] in
/-- The vertex stars cover the realization. -/
theorem iUnion_vertexOpenStar : (⋃ v, (vertexOpenStar K v : Set (FiniteRealization K))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨v, hv⟩ := positiveCoordinates_nonempty x.2.1 x.2.2.1
  exact Set.mem_iUnion.mpr ⟨v, (mem_positiveCoordinates x.1 v).1 hv⟩

private def faceBarycenter (s : Finset V) (v : V) : ℝ :=
  if v ∈ s then (s.card : ℝ)⁻¹ else 0

omit [Fintype V] in
private theorem faceBarycenter_nonneg (s : Finset V) (v : V) : 0 ≤ faceBarycenter s v := by
  unfold faceBarycenter
  split_ifs <;> positivity

omit [Fintype V] in
private theorem faceBarycenter_pos {s : Finset V} (hs : s.Nonempty) {v : V} (hv : v ∈ s) :
    0 < faceBarycenter s v := by
  simp only [faceBarycenter, ite_eq_left hv]
  exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)

private theorem sum_faceBarycenter {s : Finset V} (hs : s.Nonempty) :
    (∑ v, faceBarycenter s v) = 1 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold faceBarycenter
  calc
    _ = ∑ _v ∈ Finset.univ.filter (· ∈ s), (s.card : ℝ)⁻¹ := (Finset.sum_filter _ _).symm
    _ = (s.card : ℝ) * (s.card : ℝ)⁻¹ := by
      rw [show Finset.univ.filter (· ∈ s) = s by ext v; simp]
      simp
    _ = 1 := mul_inv_cancel₀ hcard

private theorem positiveCoordinates_faceBarycenter {s : Finset V} (hs : s.Nonempty) :
    positiveCoordinates (faceBarycenter s) = s := by
  ext v
  rw [mem_positiveCoordinates]
  constructor
  · intro h
    by_contra hv
    simp [faceBarycenter, hv] at h
  · exact faceBarycenter_pos hs

private def starRegion (s : Finset V) : Set (V → ℝ) :=
  {x | x ∈ realizationSet K ∧ ∀ v ∈ s, 0 < x v}

private def starRegionHomeomorph (s : Finset V) : starRegion K s ≃ₜ openStarIntersection K s where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem starConvex_starRegion {s : Finset V} (hs : s.Nonempty) :
    StarConvex ℝ (faceBarycenter s) (starRegion K s) := by
  intro x hx a b ha hb hab
  rcases hx with ⟨⟨hx₀, hxsum, hxface⟩, hxs⟩
  let y := a • faceBarycenter s + b • x
  have hy₀ (v : V) : 0 ≤ y v := add_nonneg
    (mul_nonneg ha (faceBarycenter_nonneg s v)) (mul_nonneg hb (hx₀ v))
  have hysum : (∑ v, y v) = 1 := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_faceBarycenter hs, hxsum, mul_one, hab]
  have hyface : positiveCoordinates y ∈ K := by
    refine (K.isRelLowerSet_faces).mem_of_le hxface ?_ (positiveCoordinates_nonempty hy₀ hysum)
    intro v hv
    rw [mem_positiveCoordinates] at hv ⊢
    by_contra hv'
    have hvx : x v = 0 := le_antisymm (le_of_not_gt hv') (hx₀ v)
    have hvs : v ∉ s := fun hs' => hv' (hxs v hs')
    simp [y, faceBarycenter, hvx, hvs] at hv
  refine ⟨⟨hy₀, hysum, hyface⟩, fun v hv => ?_⟩
  have h₀ : 0 < faceBarycenter s v := faceBarycenter_pos hs hv
  have h₁ : 0 < x v := hxs v hv
  change 0 < a * faceBarycenter s v + b * x v
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by simpa using hab
    simpa [hb'] using h₁
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' h₀) (mul_nonneg hb h₁.le)

/-- A nonempty tuple of vertices with intersecting open stars has a contractible intersection. -/
theorem contractibleSpace_openStarIntersection {s : Finset V} (hs : s.Nonempty)
    (hne : Nonempty (openStarIntersection K s)) :
    ContractibleSpace (openStarIntersection K s) := by
  let e := starRegionHomeomorph K s
  let : ContractibleSpace (starRegion K s) := (starConvex_starRegion K hs).contractibleSpace
    (by obtain ⟨x⟩ := hne; exact ⟨(e.symm x).1, (e.symm x).2⟩)
  exact e.symm.contractibleSpace

/-- The open stars at the vertices of a nonempty face have nonempty intersection. -/
theorem nonempty_openStarIntersection_of_face {s : Finset V} (hs : s ∈ K) :
    Nonempty (openStarIntersection K s) := by
  have hne := (K.isRelLowerSet_faces hs).1
  have hb : faceBarycenter s ∈ starRegion K s := by
    refine ⟨⟨faceBarycenter_nonneg s, sum_faceBarycenter hne, ?_⟩, fun _ => faceBarycenter_pos hne⟩
    rw [positiveCoordinates_faceBarycenter hne]
    exact hs
  exact ⟨starRegionHomeomorph K s ⟨_, hb⟩⟩

end AbstractSimplicialComplex
