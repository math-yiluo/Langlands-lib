import Langlands.Topology.AffineChainMesh
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Singular chains and their barycentric subdivision

For a topological space `Y`, a singular `k`-simplex is a continuous map from the standard
simplex `simplex k = Convexity.StdSimplex ℝ (Fin (k + 1))` to `Y`, and the singular `k`-chains
`SChain Y k` are the formal `ℤ`-linear combinations of singular `k`-simplices. The boundary
`sbd k : SChain Y (k + 1) → SChain Y k` is the alternating sum of the faces `σ ∘ face i`.

An affine simplex `w : Fin (k + 1) → simplex n` in a standard simplex determines the affine map
`aff w : simplex k → simplex n` sending the `j`-th vertex to `w j`, and a singular simplex
`σ : simplex n → Y` pushes affine chains of `simplex n` forward to singular chains of `Y`
(`ev σ k`). Following Hatcher, *Algebraic Topology*, Section 2.1 (proof of Proposition 2.21,
step (3)), singular barycentric subdivision `SSd` and the chain homotopy `ST` are defined on a
singular simplex `σ` by applying `ev σ` to the subdivision `sd` and the homotopy `T` of the
identity affine simplex of `simplex n` (`Langlands.Topology.AffineChain`). The affine homotopy
`T` is a variant of Hatcher's (it also subtracts the subdivided chain inside the cone), so `ST`
is the corresponding variant of his singular homotopy.

The main results are that `SSd` is a chain map (`sbd_SSd`), that `ST` is a chain homotopy from
the identity to `SSd` (`sbd_ST`), and the descriptions `SSd_iterate_single` and `ST_single` of
the iterated subdivision and of the homotopy of a single simplex `σ` as images under `ev σ` of
affine chains, so that all simplices occurring in them are `σ ∘ aff w` for affine simplices `w`
(`exists_of_mem_support_ev`).
-/

noncomputable section

open Convexity

namespace Langlands.Topology.SingularChain

open AffineChain

/-- The standard topological simplex with `k + 1` vertices. -/
abbrev simplex (k : ℕ) := StdSimplex ℝ (Fin (k + 1))

variable (Y : Type*) [TopologicalSpace Y]

/-- Singular `k`-chains: formal `ℤ`-linear combinations of continuous maps from the standard
`k`-simplex to `Y`. -/
abbrev SChain (k : ℕ) := C(simplex k, Y) →₀ ℤ

variable {Y}

/-! ### Affine maps between standard simplices -/

lemma continuous_iConvexComb {k n : ℕ} (w : Fin (k + 1) → simplex n) :
    Continuous fun s : simplex k => iConvexComb s w := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun i => ?_
  have h : ∀ s : simplex k, (iConvexComb s w).weights i = ∑ j, s.weights j * (w j).weights i :=
    fun s => by
      have := congrFun (coords_iConvexComb s w) i
      simpa using this
  simp only [Function.comp_apply, h]
  exact continuous_finsetSum _ fun j _ =>
    (StdSimplex.continuous_weights_apply ℝ j).mul continuous_const

/-- The affine map between standard simplices sending the `j`-th vertex to `w j`. -/
def aff {k n : ℕ} (w : Fin (k + 1) → simplex n) : C(simplex k, simplex n) :=
  ⟨fun s => iConvexComb s w, continuous_iConvexComb w⟩

lemma aff_apply {k n : ℕ} (w : Fin (k + 1) → simplex n) (s : simplex k) :
    aff w s = iConvexComb s w := rfl

lemma isAffineMap_aff {k n : ℕ} (w : Fin (k + 1) → simplex n) : IsAffineMap ℝ (aff w) :=
  (StdSimplex.affineMapMk (R := ℝ) w).isAffineMap

@[simp] lemma aff_single {k n : ℕ} (w : Fin (k + 1) → simplex n) (j : Fin (k + 1)) :
    aff w (StdSimplex.single j) = w j := by
  simp [aff_apply]

/-- The vertices of the standard simplex. -/
def vert (k : ℕ) : Fin (k + 1) → simplex k := fun j => StdSimplex.single j

lemma aff_vert (k : ℕ) : aff (vert k) = ContinuousMap.id (simplex k) := by
  ext1 s
  exact StdSimplex.iConvexComb_single s

lemma aff_comp_vert {k n : ℕ} (w : Fin (k + 1) → simplex n) : aff w ∘ vert k = w := by
  funext j
  exact aff_single w j

lemma aff_comp_aff {k l n : ℕ} (u : Fin (l + 1) → simplex n) (w : Fin (k + 1) → simplex l) :
    (aff u).comp (aff w) = aff (aff u ∘ w) := by
  ext1 s
  exact (isAffineMap_aff u).map_iConvexComb s w

/-- The `i`-th face map of the standard simplex, omitting the `i`-th vertex. -/
def face {k : ℕ} (i : Fin (k + 2)) : C(simplex k, simplex (k + 1)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

lemma face_apply {k : ℕ} (i : Fin (k + 2)) (s : simplex k) :
    face i s = StdSimplex.map i.succAbove s := rfl

lemma aff_comp_face {k n : ℕ} (w : Fin (k + 2) → simplex n) (i : Fin (k + 2)) :
    (aff w).comp (face i) = aff (w ∘ i.succAbove) := by
  ext1 s
  exact iConvexComb_map s i.succAbove w

/-! ### The singular boundary -/

/-- The boundary of singular chains: the alternating sum of the faces. -/
def sbd (k : ℕ) : SChain Y (k + 1) →ₗ[ℤ] SChain Y k :=
  ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    Finsupp.lmapDomain ℤ ℤ (fun σ : C(simplex (k + 1), Y) => σ.comp (face i))

lemma sbd_single (k : ℕ) (σ : C(simplex (k + 1), Y)) :
    sbd k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (σ.comp (face i)) 1 := by
  simp [sbd, LinearMap.sum_apply, Finsupp.mapDomain_single]

/-! ### Pushing affine chains forward along a singular simplex -/

/-- A singular simplex `σ` of dimension `n` sends an affine simplex `w` of `simplex n` with
`k + 1` vertices to the singular `k`-simplex `σ ∘ aff w`. -/
def ev {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ) : Chain (simplex n) (k + 1) →ₗ[ℤ] SChain Y k :=
  Finsupp.lmapDomain ℤ ℤ (fun w : Fin (k + 1) → simplex n => σ.comp (aff w))

lemma ev_single {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ) (w : Fin (k + 1) → simplex n) :
    ev σ k (Finsupp.single w 1) = Finsupp.single (σ.comp (aff w)) 1 := by
  simp [ev, Finsupp.mapDomain_single]

/-- The identity affine simplex of `simplex k`, as an affine chain. -/
def idChain (k : ℕ) : Chain (simplex k) (k + 1) := Finsupp.single (vert k) 1

lemma ev_idChain {k : ℕ} (σ : C(simplex k, Y)) :
    ev σ k (idChain k) = Finsupp.single σ 1 := by
  rw [idChain, ev_single, aff_vert]
  rfl

lemma push_idChain {k n : ℕ} (w : Fin (k + 1) → simplex n) :
    push (aff w) (k + 1) (idChain k) = Finsupp.single w 1 := by
  rw [idChain, push_single, aff_comp_vert]

lemma ev_comp_aff {n l : ℕ} (σ : C(simplex n, Y)) (u : Fin (l + 1) → simplex n) (k : ℕ)
    (z : Chain (simplex l) (k + 1)) :
    ev (σ.comp (aff u)) k z = ev σ k (push (aff u) (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      ev_single, push_single, ev_single, ContinuousMap.comp_assoc, aff_comp_aff]

lemma sbd_ev {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ) (z : Chain (simplex n) (k + 2)) :
    sbd k (ev σ (k + 1) z) = ev σ k (bd (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, ev_single, sbd_single, bd_single, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ev_single, ContinuousMap.comp_assoc, aff_comp_face]

/-- Every simplex occurring in `ev σ k z` is of the form `σ ∘ aff w` for a tuple `w` occurring
in `z`. -/
lemma exists_of_mem_support_ev {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ)
    (z : Chain (simplex n) (k + 1)) {τ : C(simplex k, Y)} (hτ : τ ∈ (ev σ k z).support) :
    ∃ w ∈ z.support, τ = σ.comp (aff w) := by
  classical
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  exact ⟨w, hw, rfl⟩

/-! ### Singular subdivision and its chain homotopy -/

/-- Singular barycentric subdivision: a singular simplex `σ` is sent to the image under `σ` of
the barycentric subdivision of the identity affine simplex. -/
def SSd (k : ℕ) : SChain Y k →ₗ[ℤ] SChain Y k :=
  Finsupp.linearCombination ℤ (fun σ : C(simplex k, Y) => ev σ k (sd (k + 1) (idChain k)))

/-- The chain homotopy between the identity and singular barycentric subdivision. -/
def ST (k : ℕ) : SChain Y k →ₗ[ℤ] SChain Y (k + 1) :=
  Finsupp.linearCombination ℤ
    (fun σ : C(simplex k, Y) => ev σ (k + 1) (T (k + 1) (idChain k)))

lemma SSd_single (k : ℕ) (σ : C(simplex k, Y)) :
    SSd k (Finsupp.single σ 1) = ev σ k (sd (k + 1) (idChain k)) := by
  simp [SSd]

lemma ST_single (k : ℕ) (σ : C(simplex k, Y)) :
    ST k (Finsupp.single σ 1) = ev σ (k + 1) (T (k + 1) (idChain k)) := by
  simp [ST]

lemma SSd_ev {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ) (z : Chain (simplex n) (k + 1)) :
    SSd k (ev σ k z) = ev σ k (sd (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, ev_single, SSd_single, ev_comp_aff, push_sd (isAffineMap_aff w), push_idChain]

lemma ST_ev {n : ℕ} (σ : C(simplex n, Y)) (k : ℕ) (z : Chain (simplex n) (k + 1)) :
    ST k (ev σ k z) = ev σ (k + 1) (T (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, ev_single, ST_single, ev_comp_aff, push_T (isAffineMap_aff w), push_idChain]

/-- Singular barycentric subdivision is a chain map. -/
theorem sbd_SSd (k : ℕ) (z : SChain Y (k + 1)) : sbd k (SSd (k + 1) z) = SSd k (sbd k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      map_zsmul, SSd_single, sbd_ev, bd_sd, ← SSd_ev, ← sbd_ev, ev_idChain]

/-- `ST` is a chain homotopy from the identity to singular barycentric subdivision. -/
theorem sbd_ST (k : ℕ) (z : SChain Y (k + 1)) :
    sbd (k + 1) (ST (k + 1) z) + ST k (sbd k z) = z - SSd (k + 1) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_sub_add_comm, ← hx, ← hy]
    abel
  | single σ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_zsmul]
    rw [← smul_add, ← smul_sub]
    congr 1
    rw [ST_single, sbd_ev, ← ev_idChain σ, sbd_ev, ST_ev, ← map_add, bd_T, map_sub, SSd_ev]

/-- The iterated subdivision of a single simplex `σ` is the image under `σ` of the iterated
subdivision of the identity affine simplex. -/
lemma SSd_iterate_single (k m : ℕ) (σ : C(simplex k, Y)) :
    (SSd k)^[m] (Finsupp.single σ 1) = ev σ k ((sd (k + 1))^[m] (idChain k)) := by
  induction m with
  | zero => simp [ev_idChain]
  | succ m ih => rw [Function.iterate_succ_apply', ih, SSd_ev, Function.iterate_succ_apply']

end Langlands.Topology.SingularChain
