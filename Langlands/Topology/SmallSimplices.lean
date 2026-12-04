import Langlands.Topology.SingularChain
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Cochains vanishing on small simplices

Let `𝒰` be a cover of a topological space `Y` by open sets. A singular simplex is `𝒰`-small
(`IsSmall 𝒰 σ`) if its image lies in a member of `𝒰`. The main result of this file,
`exists_cobd_eq`, is the cochain form of the small simplices theorem (Hatcher, *Algebraic
Topology*, Proposition 2.21): a singular cocycle `c` (with values in any abelian group) that
vanishes on all `𝒰`-small simplices is the coboundary `cobd k b` of a cochain `b` that again
vanishes on all `𝒰`-small simplices.

For the proof, a singular `n`-simplex `σ` satisfies the Lebesgue condition `Leb 𝒰 σ m` if every
point `x` of the standard simplex has the property that all points at distance at most
`(n / (n + 1)) ^ m` from `x` are sent by `σ` into one member of `𝒰`. By the mesh estimate for
barycentric subdivision, the `m`-fold subdivision of such a simplex consists of small simplices
(`SSd_iterate_mem_smallChains`); by the Lebesgue number lemma every simplex satisfies the
condition for some `m` (`exists_leb`); and the condition passes to faces (`Leb.comp_face`).
With `m σ` the least such `m` and `D m = ∑_{j < m} ST ∘ SSd ^ j`, so that
`sbd ∘ D m + D m ∘ sbd = 1 - SSd ^ m`, the primitive is `b τ = c (D (m τ) τ)`.
-/

noncomputable section

open Convexity

namespace Langlands.Topology.SingularChain

open AffineChain

variable {Y : Type*} [TopologicalSpace Y]

/-! ### Distances in the standard simplex -/

lemma norm_coords_sub_le_one {n : ℕ} (x y : simplex n) : ‖coords x - coords y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Pi.sub_apply, coords_apply, coords_apply, Real.norm_eq_abs, abs_sub_le_iff]
  have hx0 := x.weights_nonneg i
  have hy0 := y.weights_nonneg i
  have hx1 := StdSimplex.weights_apply_le_one x i
  have hy1 := StdSimplex.weights_apply_le_one y i
  constructor <;> linarith

lemma mesh_vert (k : ℕ) : Mesh (vert k) 1 := fun _ _ => norm_coords_sub_le_one _ _

lemma ratio_nonneg (n : ℕ) : (0 : ℝ) ≤ n / (n + 1) := by positivity

lemma ratio_le_one (n : ℕ) : (n : ℝ) / (n + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

lemma ratio_lt_one (n : ℕ) : (n : ℝ) / (n + 1) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

lemma ratio_le_ratio_succ (n : ℕ) : (n : ℝ) / (n + 1) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

/-! ### Small simplices and the Lebesgue condition -/

variable (𝒰 : Set (Set Y))

/-- A singular simplex is `𝒰`-small if its image lies in a member of `𝒰`. -/
def IsSmall {k : ℕ} (σ : C(simplex k, Y)) : Prop := ∃ U ∈ 𝒰, Set.range σ ⊆ U

/-- The Lebesgue condition of order `m` for a singular `n`-simplex `σ`: around every point of the
standard simplex, the points at distance at most `(n / (n + 1)) ^ m` are sent by `σ` into one
member of `𝒰`. -/
def Leb {n : ℕ} (σ : C(simplex n, Y)) (m : ℕ) : Prop :=
  ∀ x : simplex n, ∃ U ∈ 𝒰, ∀ y : simplex n,
    ‖coords x - coords y‖ ≤ ((n : ℝ) / (n + 1)) ^ m → σ y ∈ U

variable {𝒰}

lemma leb_zero_of_isSmall {n : ℕ} {σ : C(simplex n, Y)} (h : IsSmall 𝒰 σ) : Leb 𝒰 σ 0 := by
  obtain ⟨U, hU, hσ⟩ := h
  exact fun _ => ⟨U, hU, fun y _ => hσ ⟨y, rfl⟩⟩

lemma Leb.mono {n : ℕ} {σ : C(simplex n, Y)} {m m' : ℕ} (h : Leb 𝒰 σ m) (hm : m ≤ m') :
    Leb 𝒰 σ m' := by
  intro x
  obtain ⟨U, hU, hx⟩ := h x
  exact ⟨U, hU, fun y hy =>
    hx y (hy.trans (pow_le_pow_of_le_one (ratio_nonneg n) (ratio_le_one n) hm))⟩

lemma Leb.comp_face {k : ℕ} {σ : C(simplex (k + 1), Y)} {m : ℕ} (h : Leb 𝒰 σ m) (i : Fin (k + 2)) :
    Leb 𝒰 (σ.comp (face i)) m := by
  intro x
  obtain ⟨U, hU, hx⟩ := h (face i x)
  refine ⟨U, hU, fun y hy => hx (face i y) ?_⟩
  refine (norm_coords_map_sub_le (Fin.succAbove_right_injective) x y).trans (hy.trans ?_)
  exact pow_le_pow_left₀ (ratio_nonneg k) (ratio_le_ratio_succ k) m

/-- Every singular simplex satisfies the Lebesgue condition of some order, by the Lebesgue number
lemma. -/
lemma exists_leb (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ∀ y, ∃ U ∈ 𝒰, y ∈ U) {n : ℕ}
    (σ : C(simplex n, Y)) : ∃ m, Leb 𝒰 σ m := by
  have hemb := StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))
  have hopen : ∀ U : 𝒰, ∃ O : Set (Fin (n + 1) → ℝ), IsOpen O ∧
      (fun t : simplex n => (t.weights : Fin (n + 1) → ℝ)) ⁻¹' O = σ ⁻¹' U := fun U =>
    hemb.isInducing.isOpen_iff.1 ((h𝒰 U.1 U.2).preimage σ.continuous)
  choose O hO hOσ using hopen
  have hK : IsCompact (Set.range (coords : simplex n → Fin (n + 1) → ℝ)) :=
    isCompact_range hemb.continuous
  have hcover : Set.range (coords : simplex n → Fin (n + 1) → ℝ) ⊆ ⋃ U, O U := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨U, hU, hx⟩ := hcov (σ x)
    refine Set.mem_iUnion.2 ⟨⟨U, hU⟩, ?_⟩
    have : x ∈ σ ⁻¹' U := hx
    rw [← hOσ ⟨U, hU⟩] at this
    exact this
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK hO hcover
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (ratio_lt_one n)
  refine ⟨m, fun x => ?_⟩
  obtain ⟨U, hU⟩ := hleb (coords x) ⟨x, rfl⟩
  refine ⟨U.1, U.2, fun y hy => ?_⟩
  have hy' : coords y ∈ O U := by
    refine hU ?_
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hy.trans_lt hm
  have : y ∈ (fun t : simplex n => (t.weights : Fin (n + 1) → ℝ)) ⁻¹' O U := hy'
  rw [hOσ U] at this
  exact this

/-! ### Small chains -/

variable (𝒰) in
/-- The singular `k`-chains supported on `𝒰`-small simplices. -/
abbrev smallChains (k : ℕ) : Submodule ℤ (SChain Y k) :=
  Finsupp.supported ℤ ℤ {σ : C(simplex k, Y) | IsSmall 𝒰 σ}

lemma isSmall_comp_aff {k n : ℕ} {σ : C(simplex n, Y)} (h : IsSmall 𝒰 σ)
    (w : Fin (k + 1) → simplex n) : IsSmall 𝒰 (σ.comp (aff w)) := by
  obtain ⟨U, hU, hσ⟩ := h
  exact ⟨U, hU, fun _ ⟨p, hp⟩ => hσ ⟨aff w p, hp⟩⟩

lemma ST_mem_smallChains {k : ℕ} {z : SChain Y k} (hz : z ∈ smallChains 𝒰 k) :
    ST k z ∈ smallChains 𝒰 (k + 1) := by
  refine map_mem_supported _ (fun σ hσ => ?_) hz
  rw [ST_single, Finsupp.mem_supported]
  intro τ hτ
  obtain ⟨w, -, rfl⟩ := exists_of_mem_support_ev σ (k + 1) _ hτ
  exact isSmall_comp_aff hσ w

/-- The `m`-fold subdivision of a simplex satisfying the Lebesgue condition of order `m` consists
of small simplices. -/
lemma SSd_iterate_mem_smallChains {k m : ℕ} {σ : C(simplex k, Y)} (h : Leb 𝒰 σ m) :
    (SSd k)^[m] (Finsupp.single σ 1) ∈ smallChains 𝒰 k := by
  rw [SSd_iterate_single, Finsupp.mem_supported]
  intro τ hτ
  obtain ⟨w, hw, rfl⟩ := exists_of_mem_support_ev σ k _ hτ
  have hmesh : Mesh w ((k / (k + 1)) ^ m * 1) :=
    (Finsupp.mem_supported ℤ _).1 (mesh_of_mem_supported_sd_iterate k m
      (Finsupp.single_mem_supported ℤ 1 (mesh_vert k))) hw
  rw [mul_one] at hmesh
  obtain ⟨U, hU, hx⟩ := h (w 0)
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact hx _ (norm_sub_of_mesh hmesh p)

/-! ### Cochains -/

variable {M : Type*} [AddCommGroup M]

/-- The coboundary of a singular cochain, given as a function on singular simplices. -/
def cobd (k : ℕ) (c : C(simplex k, Y) → M) : C(simplex (k + 1), Y) → M :=
  fun σ => Finsupp.linearCombination ℤ c (sbd k (Finsupp.single σ 1))

lemma cobd_apply (k : ℕ) (c : C(simplex k, Y) → M) (σ : C(simplex (k + 1), Y)) :
    cobd k c σ = ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • c (σ.comp (face i)) := by
  simp [cobd, sbd_single, map_sum]

lemma linearCombination_sbd (k : ℕ) (c : C(simplex k, Y) → M) (z : SChain Y (k + 1)) :
    Finsupp.linearCombination ℤ c (sbd k z) = Finsupp.linearCombination ℤ (cobd k c) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
      Finsupp.linearCombination_single, one_smul, cobd]

lemma linearCombination_eq_zero_of_mem_smallChains {k : ℕ} {c : C(simplex k, Y) → M}
    (hc : ∀ σ, IsSmall 𝒰 σ → c σ = 0) {z : SChain Y k} (hz : z ∈ smallChains 𝒰 k) :
    Finsupp.linearCombination ℤ c z = 0 := by
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  show z σ • c σ = 0
  rw [hc σ ((Finsupp.mem_supported ℤ z).1 hz hσ), smul_zero]

/-! ### The iterated chain homotopy -/

/-- The chain homotopy `∑_{j < m} ST ∘ SSd ^ j` between the identity and `SSd ^ m`. -/
def D (k m : ℕ) : SChain Y k →ₗ[ℤ] SChain Y (k + 1) :=
  ∑ j ∈ Finset.range m, ST k ∘ₗ (SSd k) ^ j

lemma D_apply (k m : ℕ) (z : SChain Y k) :
    D k m z = ∑ j ∈ Finset.range m, ST k ((SSd k)^[j] z) := by
  simp [D, LinearMap.sum_apply, Module.End.pow_apply]

lemma D_succ (k m : ℕ) (z : SChain Y k) : D k (m + 1) z = D k m z + ST k ((SSd k)^[m] z) := by
  rw [D_apply, D_apply, Finset.sum_range_succ]

lemma sbd_SSd_iterate (k m : ℕ) (z : SChain Y (k + 1)) :
    sbd k ((SSd (k + 1))^[m] z) = (SSd k)^[m] (sbd k z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', sbd_SSd, ih, Function.iterate_succ_apply']

theorem sbd_D (k m : ℕ) (z : SChain Y (k + 1)) :
    sbd (k + 1) (D (k + 1) m z) + D k m (sbd k z) = z - (SSd (k + 1))^[m] z := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D_succ, D_succ, map_add, add_add_add_comm, ih, ← sbd_SSd_iterate, sbd_ST,
      Function.iterate_succ_apply']
    abel

/-- Adding the terms of order at least `m'` to the homotopy does not change the value of a
cochain vanishing on small simplices, once the Lebesgue condition of order `m'` holds. -/
lemma linearCombination_D_eq {k : ℕ} {c : C(simplex (k + 1), Y) → M}
    (hc : ∀ σ, IsSmall 𝒰 σ → c σ = 0) {τ : C(simplex k, Y)} {m' : ℕ} (h : Leb 𝒰 τ m')
    {m : ℕ} (hm : m' ≤ m) :
    Finsupp.linearCombination ℤ c (D k m (Finsupp.single τ 1)) =
      Finsupp.linearCombination ℤ c (D k m' (Finsupp.single τ 1)) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [D_succ, map_add, ih,
      linearCombination_eq_zero_of_mem_smallChains hc
        (ST_mem_smallChains (SSd_iterate_mem_smallChains (h.mono hm))), add_zero]

/-! ### The small simplices theorem for cochains -/

/-- A singular cocycle vanishing on the simplices that are small for an open cover is the
coboundary of a cochain that again vanishes on small simplices. -/
theorem exists_cobd_eq (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ∀ y, ∃ U ∈ 𝒰, y ∈ U) {k : ℕ}
    (c : C(simplex (k + 1), Y) → M) (hc : cobd (k + 1) c = 0)
    (hsmall : ∀ σ, IsSmall 𝒰 σ → c σ = 0) :
    ∃ b : C(simplex k, Y) → M, (∀ τ, IsSmall 𝒰 τ → b τ = 0) ∧ cobd k b = c := by
  classical
  let ord : ∀ {n : ℕ}, C(simplex n, Y) → ℕ := fun σ => Nat.find (exists_leb h𝒰 hcov σ)
  have hord : ∀ {n : ℕ} (σ : C(simplex n, Y)), Leb 𝒰 σ (ord σ) :=
    fun σ => Nat.find_spec (exists_leb h𝒰 hcov σ)
  have hord_le : ∀ {n : ℕ} (σ : C(simplex n, Y)) {m : ℕ}, Leb 𝒰 σ m → ord σ ≤ m :=
    fun σ _ h => Nat.find_min' (exists_leb h𝒰 hcov σ) h
  refine ⟨fun τ => Finsupp.linearCombination ℤ c (D k (ord τ) (Finsupp.single τ 1)),
    fun τ hτ => ?_, ?_⟩
  · have h0 : ord τ = 0 := Nat.le_zero.1 (hord_le τ (leb_zero_of_isSmall hτ))
    simp only [h0, D, Finset.range_zero, Finset.sum_empty, LinearMap.zero_apply, map_zero]
  · funext σ
    have key := sbd_D k (ord σ) (Finsupp.single σ 1)
    have hσ : Finsupp.single σ (1 : ℤ) = (SSd (k + 1))^[ord σ] (Finsupp.single σ 1) +
        (sbd (k + 1) (D (k + 1) (ord σ) (Finsupp.single σ 1)) +
          D k (ord σ) (sbd k (Finsupp.single σ 1))) := by
      rw [key]
      abel
    have hcσ : c σ = Finsupp.linearCombination ℤ c (Finsupp.single σ 1) := by
      rw [Finsupp.linearCombination_single, one_smul]
    rw [hcσ, hσ, map_add, map_add,
      linearCombination_eq_zero_of_mem_smallChains hsmall
        (SSd_iterate_mem_smallChains (hord σ)),
      linearCombination_sbd, hc, Finsupp.linearCombination_zero, LinearMap.zero_apply, zero_add,
      zero_add, sbd_single, map_sum, map_sum, cobd_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul]
    congr 1
    exact (linearCombination_D_eq hsmall (hord (σ.comp (face i)))
      (hord_le _ ((hord σ).comp_face i))).symm

end Langlands.Topology.SingularChain
