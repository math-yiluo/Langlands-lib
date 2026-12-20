import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Projected coroots for twisted spectral terms

Use coinvariants on Levi heights modulo the central directions. The equivalence
with the quotient of fixed spaces makes the number of derivative slots intrinsic.
-/

noncomputable section

set_option autoImplicit false

open Module LinearMap Finset

namespace Langlands.TraceFormula.TwistedDiscrete.TwistedCoroots

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
  (S : Submodule ℝ A) (t : Module.End ℝ A)

/-- Central and moving directions in the heights of the underlying Levi. -/
def relations : Submodule ℝ A := S ⊔ LinearMap.range (t - 1)

/-- Heights of the twisted Levi. -/
def fixed : Submodule ℝ A := LinearMap.ker (t - 1)

/-- Central heights fixed by the twist, regarded as a subspace of `fixed t`. -/
def fixedCentre : Submodule ℝ (fixed t) := S.comap (fixed t).subtype

/-- Average over a period on Levi heights. -/
def average (n : ℕ) : Module.End ℝ A := (n : ℝ)⁻¹ • ∑ j ∈ range n, t ^ j

theorem mkQ_twist (x : A) : (relations S t).mkQ (t x) = (relations S t).mkQ x := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact (le_sup_right : LinearMap.range (t - 1) ≤ relations S t) ⟨x, rfl⟩

variable {n : ℕ}

theorem mkQ_average (hn : 0 < n) (x : A) :
    (relations S t).mkQ (average t n x) = (relations S t).mkQ x := by
  have hp (j : ℕ) : (relations S t).mkQ ((t ^ j) x) = (relations S t).mkQ x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, mkQ_twist, ih]
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  simp only [hp, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0) _

theorem average_mem_fixed (ht : t ^ n = 1) (x : A) : average t n x ∈ fixed t := by
  have h : (t - 1) * average t n = 0 := by
    rw [average, mul_smul_comm, mul_geom_sum, ht, sub_self, smul_zero]
  exact LinearMap.congr_fun h x

theorem average_of_fixed (hn : 0 < n) (x : fixed t) : average t n x.val = x.val := by
  have hx : t x.val = x.val := sub_eq_zero.mp x.property
  have hp (j : ℕ) : (t ^ j) x.val = x.val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply]
  simp only [hp, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0) _

theorem average_mem (hS : S ≤ S.comap t) {x : A} (hx : x ∈ S) : average t n x ∈ S := by
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply]
  apply S.smul_mem
  refine S.sum_mem fun j hj => ?_
  clear hj
  induction j with
  | zero => exact hx
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hS ih

/-- Restricting projection to the fixed space only kills fixed central directions. -/
theorem ker_fixed (hS : S ≤ S.comap t) (hn : 0 < n) (ht : t ^ n = 1) :
    LinearMap.ker ((relations S t).mkQ.comp (fixed t).subtype) = fixedCentre S t := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change x.val ∈ S ⊔ LinearMap.range (t - 1) ↔ x.val ∈ S
  refine ⟨fun hx => ?_, fun hx => (le_sup_left : S ≤ relations S t) hx⟩
  obtain ⟨s, hs, _, ⟨y, rfl⟩, he⟩ := Submodule.mem_sup.mp hx
  have hz : average t n * (t - 1) = 0 := by
    rw [average, smul_mul_assoc, geom_sum_mul, ht, sub_self, smul_zero]
  rw [← average_of_fixed t hn x, ← he, map_add, ← Module.End.mul_apply, hz,
    LinearMap.zero_apply, add_zero]
  exact average_mem S t hS hs

theorem surjective_fixed (hn : 0 < n) (ht : t ^ n = 1) :
    Function.Surjective ((relations S t).mkQ.comp (fixed t).subtype) := by
  intro y
  obtain ⟨x, rfl⟩ := (relations S t).mkQ_surjective y
  exact ⟨⟨average t n x, average_mem_fixed t ht x⟩, mkQ_average S t hn x⟩

/-- The quotient of the fixed spaces is canonically the quotient by central
and moving directions. -/
def fixedEquiv (hS : S ≤ S.comap t) (hn : 0 < n) (ht : t ^ n = 1) :
    ((fixed t) ⧸ (fixedCentre S t)) ≃ₗ[ℝ] (A ⧸ relations S t) :=
  (Submodule.quotEquivOfEq _ _ (ker_fixed S t hS hn ht).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (surjective_fixed S t hn ht))

theorem fixedEquiv_mkQ (hS : S ≤ S.comap t) (hn : 0 < n) (ht : t ^ n = 1)
    (x : fixed t) : fixedEquiv S t hS hn ht ((fixedCentre S t).mkQ x) =
      (relations S t).mkQ x.val := by
  simp [fixedEquiv, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- Number of derivatives in the twisted spectral term. -/
def degree : ℕ := finrank ℝ (A ⧸ relations S t)

variable [FiniteDimensional ℝ A]

theorem degree_add_fixedCentre (hS : S ≤ S.comap t) (hn : 0 < n) (ht : t ^ n = 1) :
    degree S t + finrank ℝ (fixedCentre S t) = finrank ℝ (fixed t) := by
  rw [degree, ← (fixedEquiv S t hS hn ht).finrank_eq]
  exact (fixedCentre S t).finrank_quotient_add_finrank

theorem degree_le : degree S t ≤ finrank ℝ (A ⧸ S) := by
  have h := Submodule.finrank_mono (show S ≤ relations S t from le_sup_left)
  have h₁ := S.finrank_quotient_add_finrank
  have h₂ := (relations S t).finrank_quotient_add_finrank
  unfold degree
  omega

omit [FiniteDimensional ℝ A] in
theorem degree_one : degree S 1 = finrank ℝ (A ⧸ S) := by
  have h : relations S 1 = S := by simp [relations]
  exact (Submodule.quotEquivOfEq _ _ h).finrank_eq

variable {ι : Type*} (coroot : ι → A)

/-- Ordered tuples of positive coroots whose images form a basis. The input
coroots have already been mapped to the heights of the underlying Levi. -/
def orderedBases : Set (Fin (degree S t) → ι) :=
  {β | ∃ b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t),
    ∀ i, b i = (relations S t).mkQ (coroot (β i))}

omit [FiniteDimensional ℝ A] in
theorem orderedBases_nonempty [Finite ι]
    (hc : S ⊔ Submodule.span ℝ (Set.range coroot) = ⊤) :
    (orderedBases S t coroot).Nonempty := by
  classical
  let v := (relations S t).mkQ ∘ coroot
  have hv : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [show Set.range v = (relations S t).mkQ '' Set.range coroot from
      (Set.range_comp _ _), ← Submodule.map_span, Submodule.map_mkQ_eq_top]
    apply top_unique
    rw [← hc]
    exact sup_le_sup_right (show S ≤ relations S t from le_sup_left) _
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' ℝ v
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofInjective a ha
  let b := Basis.mk hli (hs.trans hv).ge
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = degree S t from
    (finrank_eq_card_basis b).symm)
  refine ⟨a ∘ e.symm, b.reindex e, fun i => ?_⟩
  simp [b, v]

variable {S t coroot} {β : Fin (degree S t) → ι}

/-- Pairing with the ordered tuple identifies the dual spectral space with
one independent real variable per derivative. -/
def coordinates (hβ : β ∈ orderedBases S t coroot) :
    ((A ⧸ relations S t) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (degree S t) → ℝ) :=
  (hβ.choose.constr ℝ).symm

omit [FiniteDimensional ℝ A] in
theorem coordinates_apply (hβ : β ∈ orderedBases S t coroot)
    (l : (A ⧸ relations S t) →ₗ[ℝ] ℝ) (i : Fin (degree S t)) :
    coordinates hβ l i = l ((relations S t).mkQ (coroot (β i))) := by
  rw [coordinates, Basis.constr_symm_apply, hβ.choose_spec i]

omit [FiniteDimensional ℝ A] in
theorem interpolation (hβ : β ∈ orderedBases S t coroot) (μ : Fin (degree S t) → A →ₗ[ℝ] ℝ) :
    ∃! l : (A ⧸ relations S t) →ₗ[ℝ] ℝ, ∀ i,
      l ((relations S t).mkQ (coroot (β i))) = μ i (coroot (β i)) := by
  let y := fun i => μ i (coroot (β i))
  refine ⟨(coordinates hβ).symm y, fun i => ?_, fun l hl => ?_⟩
  · rw [← coordinates_apply hβ, LinearEquiv.apply_symm_apply]
  · apply (coordinates hβ).injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun i => (coordinates_apply hβ l i).trans (hl i)

namespace GL3

/-- Differences of successive diagonal heights. -/
def differences : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.1 - x.2.1, x.2.1 - x.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp [mul_sub]

/-- Scalar heights. -/
def centre := LinearMap.ker differences

/-- The pinned contragredient on diagonal heights. -/
def twist : Module.End ℝ (ℝ × ℝ × ℝ) where
  toFun x := (-x.2.2, -x.2.1, -x.1)
  map_add' x y := by simp [add_comm]
  map_smul' r x := by simp

theorem period : twist ^ 2 = 1 := by
  apply LinearMap.ext
  intro x
  simp [pow_two, Module.End.mul_apply, twist]

/-- The coordinate on the twisted quotient. -/
def outerDifference : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x := x.1 - x.2.2
  map_add' x y := by simp; ring
  map_smul' r x := by simp [mul_sub]

theorem relations_eq : relations centre twist = LinearMap.ker outerDifference := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      change (x.1 - x.2.1, x.2.1 - x.2.2) = ((0, 0) : ℝ × ℝ) at hx
      change x.1 - x.2.2 = 0
      exact sub_eq_zero.mpr ((sub_eq_zero.mp (Prod.mk.inj hx).1).trans
        (sub_eq_zero.mp (Prod.mk.inj hx).2))
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      simp [outerDifference, twist]
      ring
  · intro x hx
    have h : x.2.2 = x.1 := (sub_eq_zero.mp (show x.1 - x.2.2 = 0 from hx)).symm
    refine Submodule.mem_sup.mpr ⟨(x.1, x.1, x.1), ?_, _,
      ⟨(0, (x.1 - x.2.1) / 2, 0), rfl⟩, ?_⟩
    · simp [centre, differences]
    · ext <;> simp [twist, h]
      ring

theorem ordinary_degree : degree centre 1 = 2 := by
  have hs : Function.Surjective differences := by
    rintro ⟨x,y⟩
    exact ⟨(x, 0, -y), by simp [differences]⟩
  rw [degree_one, centre, (LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq]
  simp [Module.finrank_prod]

theorem twisted_degree : degree centre twist = 1 := by
  have hs : Function.Surjective outerDifference := by
    intro x
    exact ⟨(x, 0, 0), by simp [outerDifference]⟩
  rw [degree, (Submodule.quotEquivOfEq _ _ relations_eq).finrank_eq,
    (LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq, Module.finrank_self]

/-- The two positive simple coroots have equal nonzero images. -/
theorem simple_coroots :
    (relations centre twist).mkQ (1, -1, 0) = (relations centre twist).mkQ (0, 1, -1) ∧
    (relations centre twist).mkQ (1, -1, 0) ≠ 0 := by
  constructor
  · exact (mkQ_twist centre twist (1, -1, 0)).symm.trans (by simp [twist])
  · rw [Ne, ← LinearMap.mem_ker, Submodule.ker_mkQ, relations_eq, LinearMap.mem_ker]
    simp [outerDifference]

end GL3

end Langlands.TraceFormula.TwistedDiscrete.TwistedCoroots
