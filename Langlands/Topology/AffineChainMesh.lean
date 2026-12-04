import Langlands.Topology.AffineChain
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.BigOperators

/-!
# The mesh of barycentric subdivisions in a standard simplex

For a finite type `ι`, a point `s` of the standard simplex `Convexity.StdSimplex ℝ ι` has the
coordinate vector `coords s : ι → ℝ` (its weights), and we measure distances by the sup norm
`‖coords s - coords t‖`. A vertex tuple `v` has mesh at most `r` (`Mesh v r`) if all distances
between its vertices are at most `r`, and a point lies in the hull of `v` (`InHull v p`) if it is
a convex combination of the vertices.

The main result is the classical mesh estimate for barycentric subdivision (Hatcher,
*Algebraic Topology*, Section 2.1, proof of Proposition 2.21, step (1)): if `v` has `k + 1`
vertices and mesh at most `r`, then every vertex tuple occurring in `sd (k + 1) [v]` has its
vertices in the hull of `v` and mesh at most `k / (k + 1) * r`
(`Langlands.Topology.AffineChain.mem_support_sd`). Iterating, the tuples occurring in the
`m`-fold subdivision have mesh at most `(k / (k + 1)) ^ m * r` (`mesh_of_mem_supported_sd_iterate`).

The file also records two facts used for singular simplices: the vertex tuple of the standard
simplex has mesh at most `1` (`mesh_vertices`), and the face maps `StdSimplex.map g` along
injective maps `g` do not increase distances (`norm_coords_map_sub_le`).
-/

noncomputable section

open Convexity

namespace Langlands.Topology.AffineChain

/-! ### Supported chains -/

/-- A linear map of free abelian groups sends chains supported on `s` to chains supported on `t`
as soon as it does so for the basis elements of `s`. -/
lemma map_mem_supported {α β : Type*} (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) {s : Set α} {t : Set β}
    (h : ∀ a ∈ s, f (Finsupp.single a 1) ∈ Finsupp.supported ℤ ℤ t) {z : α →₀ ℤ}
    (hz : z ∈ Finsupp.supported ℤ ℤ s) : f z ∈ Finsupp.supported ℤ ℤ t := by
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact h a ha
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-! ### Coordinates and distances -/

variable {ι : Type*}

/-- The coordinate vector (the weights) of a point of the standard simplex. -/
def coords (s : StdSimplex ℝ ι) : ι → ℝ := fun i => s.weights i

@[simp] lemma coords_apply (s : StdSimplex ℝ ι) (i : ι) : coords s i = s.weights i := rfl

/-- A vertex tuple has mesh at most `r` if all distances between its vertices are at most `r`. -/
def Mesh [Fintype ι] {k : ℕ} (v : Fin k → StdSimplex ℝ ι) (r : ℝ) : Prop :=
  ∀ i j, ‖coords (v i) - coords (v j)‖ ≤ r

/-- A point lies in the hull of a vertex tuple if it is a convex combination of the vertices. -/
def InHull {k : ℕ} (v : Fin k → StdSimplex ℝ ι) (p : StdSimplex ℝ ι) : Prop :=
  ∃ s : StdSimplex ℝ (Fin k), p = iConvexComb s v

lemma weights_iConvexComb' {J : Type*} (s : StdSimplex ℝ J) (v : J → StdSimplex ℝ ι) :
    (iConvexComb s v).weights = s.weights.sum (fun j r => r • (v j).weights) := by
  simp [iConvexComb, Finsupp.sum_mapDomain_index, add_smul]

lemma coords_iConvexComb {J : Type*} [Fintype J] (s : StdSimplex ℝ J) (v : J → StdSimplex ℝ ι) :
    coords (iConvexComb s v) = ∑ j, s.weights j • coords (v j) := by
  funext i
  rw [coords_apply, weights_iConvexComb', Finsupp.sum_fintype _ _ (by simp)]
  simp [Finset.sum_apply]

lemma inHull_bary {k : ℕ} (v : Fin (k + 1) → StdSimplex ℝ ι) : InHull v (bary v) :=
  ⟨_, rfl⟩

lemma InHull.comp {k l : ℕ} {v : Fin k → StdSimplex ℝ ι} {g : Fin l → Fin k}
    {p : StdSimplex ℝ ι} (h : InHull (v ∘ g) p) : InHull v p := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s.map g, by rw [iConvexComb_map]; rfl⟩

variable [Fintype ι]

lemma norm_sub_iConvexComb_le_sum {J : Type*} [Fintype J] (p : StdSimplex ℝ ι)
    (s : StdSimplex ℝ J) (v : J → StdSimplex ℝ ι) :
    ‖coords p - coords (iConvexComb s v)‖ ≤ ∑ j, s.weights j * ‖coords p - coords (v j)‖ := by
  have hsum : ∑ j, s.weights j = 1 := s.total_of_fintype
  have e : coords p - coords (iConvexComb s v) =
      ∑ j, s.weights j • (coords p - coords (v j)) := by
    rw [coords_iConvexComb]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (s.weights_nonneg j)]

/-- A point at distance at most `r` from all vertices is at distance at most `r` from every
convex combination of them. -/
lemma norm_sub_iConvexComb_le {J : Type*} [Fintype J] (p : StdSimplex ℝ ι)
    (s : StdSimplex ℝ J) (v : J → StdSimplex ℝ ι) {r : ℝ}
    (h : ∀ j, ‖coords p - coords (v j)‖ ≤ r) :
    ‖coords p - coords (iConvexComb s v)‖ ≤ r := by
  refine (norm_sub_iConvexComb_le_sum p s v).trans ?_
  calc ∑ j, s.weights j * ‖coords p - coords (v j)‖ ≤ ∑ j, s.weights j * r :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (s.weights_nonneg j)
    _ = r := by rw [← Finset.sum_mul, s.total_of_fintype, one_mul]

lemma Mesh.nonneg {k : ℕ} {v : Fin (k + 1) → StdSimplex ℝ ι} {r : ℝ} (hv : Mesh v r) :
    0 ≤ r := by
  simpa using hv 0 0

/-- The barycenter of a tuple with `k + 1` vertices and mesh at most `r` is at distance at most
`k / (k + 1) * r` from each vertex. -/
lemma norm_sub_bary_le {k : ℕ} {v : Fin (k + 1) → StdSimplex ℝ ι} {r : ℝ} (hv : Mesh v r)
    (j : Fin (k + 1)) :
    ‖coords (v j) - coords (bary v)‖ ≤ k / (k + 1) * r := by
  refine (norm_sub_iConvexComb_le_sum (v j) _ v).trans ?_
  simp only [StdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, norm_zero,
    zero_add]
  have hle : ∑ i ∈ Finset.univ.erase j, ‖coords (v j) - coords (v i)‖ ≤ k * r := by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase j)
      (fun i => ‖coords (v j) - coords (v i)‖) r (fun i _ => hv j i)
    simpa [Finset.card_erase_of_mem] using this
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [div_mul_eq_mul_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hle hk.le

/-- Putting a point in front of a tuple keeps the mesh bounded if the point is close to all
vertices of the tuple. -/
lemma mesh_cons {k : ℕ} (y : StdSimplex ℝ ι) (w : Fin k → StdSimplex ℝ ι) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hy : ∀ j, ‖coords y - coords (w j)‖ ≤ ρ) (hw : Mesh w ρ) :
    Mesh (Fin.cons y w : Fin (k + 1) → StdSimplex ℝ ι) ρ := by
  intro a b
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · simpa using hρ
  · simpa using hy b
  · simpa [norm_sub_rev] using hy a
  · simpa using hw a b

/-- The mesh estimate for one barycentric subdivision. -/
theorem mem_support_sd (k : ℕ) (v : Fin (k + 1) → StdSimplex ℝ ι) {r : ℝ} (hv : Mesh v r)
    (w : Fin (k + 1) → StdSimplex ℝ ι) (hw : w ∈ (sd (k + 1) (Finsupp.single v 1)).support) :
    (∀ j, InHull v (w j)) ∧ Mesh w (k / (k + 1) * r) := by
  classical
  induction k generalizing r with
  | zero =>
    rw [sd_succ_single] at hw
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => j.elim0) j
      exact inHull_bary v
    · intro a b
      have ha : a = 0 := Fin.fin_one_eq_zero a
      have hb : b = 0 := Fin.fin_one_eq_zero b
      subst ha hb
      simp
  | succ k ih =>
    have hr := hv.nonneg
    rw [sd_succ_single] at hw
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    rw [bd_single, map_sum] at hw'
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hw')
    rw [map_zsmul] at hi
    have hi' := Finsupp.support_smul hi
    have hvi : Mesh (v ∘ i.succAbove) r := fun a b => hv _ _
    obtain ⟨hhull, hmesh⟩ := ih (v ∘ i.succAbove) hvi w' hi'
    have hk : (k : ℝ) / (k + 1) * r ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1) * r := by
      refine mul_le_mul_of_nonneg_right ?_ hr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have hhull' : ∀ j, InHull v (w' j) := fun j => (hhull j).comp
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact inHull_bary v
      · exact hhull' j
    · refine mesh_cons _ _ (by positivity) (fun j => ?_) (fun a b => (hmesh a b).trans hk)
      obtain ⟨s, hs⟩ := hhull' j
      rw [hs]
      refine norm_sub_iConvexComb_le _ s v fun l => ?_
      rw [norm_sub_rev]
      exact norm_sub_bary_le hv l

/-- Barycentric subdivision sends chains of tuples with mesh at most `r` to chains of tuples with
mesh at most `k / (k + 1) * r`. -/
theorem sd_mem_supported_mesh (k : ℕ) {r : ℝ} {z : Chain (StdSimplex ℝ ι) (k + 1)}
    (hz : z ∈ Finsupp.supported ℤ ℤ {w | Mesh w r}) :
    sd (k + 1) z ∈ Finsupp.supported ℤ ℤ {w | Mesh w (k / (k + 1) * r)} := by
  refine map_mem_supported _ (fun v hv => ?_) hz
  rw [Finsupp.mem_supported]
  intro w hw
  exact (mem_support_sd k v hv w hw).2

/-- The `m`-fold barycentric subdivision of a tuple with mesh at most `r` consists of tuples with
mesh at most `(k / (k + 1)) ^ m * r`. -/
theorem mesh_of_mem_supported_sd_iterate (k m : ℕ) {r : ℝ} {z : Chain (StdSimplex ℝ ι) (k + 1)}
    (hz : z ∈ Finsupp.supported ℤ ℤ {w | Mesh w r}) :
    (sd (k + 1))^[m] z ∈ Finsupp.supported ℤ ℤ {w | Mesh w ((k / (k + 1)) ^ m * r)} := by
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := sd_mem_supported_mesh k ih
    rwa [← mul_assoc, ← pow_succ'] at this

/-- Every point of the hull of a tuple with mesh at most `r` is at distance at most `r` from the
first vertex. -/
lemma norm_sub_of_mesh {k : ℕ} {w : Fin (k + 1) → StdSimplex ℝ ι} {r : ℝ} (hw : Mesh w r)
    (s : StdSimplex ℝ (Fin (k + 1))) :
    ‖coords (w 0) - coords (iConvexComb s w)‖ ≤ r :=
  norm_sub_iConvexComb_le _ s w fun j => hw 0 j

/-! ### The standard simplex -/

/-- The vertices of the standard simplex have mesh at most `1`. -/
lemma mesh_vertices [DecidableEq ι] :
    Mesh (k := Fintype.card ι) (fun i => StdSimplex.single ((Fintype.equivFin ι).symm i)) 1 := by
  intro i j
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
  simp only [Pi.sub_apply, coords_apply, StdSimplex.single, Finsupp.single_apply,
    Real.norm_eq_abs]
  split_ifs <;> simp

/-- The face maps `StdSimplex.map g` along injective maps do not increase distances. -/
lemma norm_coords_map_sub_le {κ : Type*} [Fintype κ] {g : κ → ι} (hg : Function.Injective g)
    (s t : StdSimplex ℝ κ) :
    ‖coords (s.map g) - coords (t.map g)‖ ≤ ‖coords s - coords t‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  by_cases ha : a ∈ Set.range g
  · obtain ⟨b, rfl⟩ := ha
    simp only [Pi.sub_apply, coords_apply, StdSimplex.weights_map,
      Finsupp.mapDomain_apply_of_injective hg]
    exact norm_le_pi_norm (coords s - coords t) b
  · simp only [Pi.sub_apply, coords_apply, StdSimplex.weights_map,
      Finsupp.mapDomain_of_notMem_range _ _ ha, sub_zero, norm_zero]
    exact norm_nonneg _

end Langlands.Topology.AffineChain
