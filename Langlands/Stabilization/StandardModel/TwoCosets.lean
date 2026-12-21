import Langlands.Stabilization.StandardModel.MatrixLocus
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Matrix induction on a group with two cosets -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Matrix

variable {n m : ℕ} {H E : Subgroup (ComplexGL n)}

/-- The presentation of an extension as two distinct right cosets. -/
structure TwoCosets (H E : Subgroup (ComplexGL n)) where
  g : ComplexGL n
  outside : g ∉ H
  mem : ∀ x, x ∈ E ↔ x ∈ H ∨ x * g⁻¹ ∈ H

namespace TwoCosets

variable (D : TwoCosets H E)

include D in
theorem le : H ≤ E := fun x hx => (D.mem x).mpr (.inl hx)

theorem g_mem : D.g ∈ E := (D.mem _).mpr (.inr (by simp))

include D in
theorem mul_iff {x y} (hx : x ∈ E) (hy : y ∈ E) :
    x * y ∈ H ↔ (x ∈ H ↔ y ∈ H) := by
  by_cases h : x ∈ H
  · simp [H.mul_mem_cancel_left h, h]
  by_cases k : y ∈ H
  · simp [H.mul_mem_cancel_right k, k, h]
  have hx' := ((D.mem x).mp hx).resolve_left h
  have hy' := ((D.mem _).mp (E.inv_mem hy)).resolve_left (mt H.inv_mem_iff.mp k)
  have hm := H.mul_mem hx' (H.inv_mem hy')
  simpa [h, k, mul_assoc] using hm

private abbrev Slot (m : ℕ) := Fin m ⊕ Fin 1
private abbrev Both (m : ℕ) := Slot m ⊕ Slot m

private def number (m : ℕ) : Both m ≃ Fin ((m + 1) + (m + 1)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv

variable (q : H →* ComplexGL m)

open scoped Classical in
private def block (x : ComplexGL n) : Matrix (Slot m) (Slot m) ℂ :=
  if h : x ∈ H then fromBlocks (q ⟨x, h⟩).val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0

private theorem block_in {x} (hx : x ∈ H) :
    block q x = fromBlocks (q ⟨x, hx⟩).val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
  dite_eq_left hx

private theorem block_out {x} (hx : x ∉ H) : block q x = 0 := dite_eq_right hx

private theorem block_mul (a : ComplexGL n) {b} (hb : b ∈ H) :
    block q (a * b) = block q a * block q b := by
  by_cases ha : a ∈ H
  · rw [block_in q (H.mul_mem ha hb), block_in q ha, block_in q hb, fromBlocks_multiply,
        show (⟨a * b, _⟩ : H) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
    simp
  · rw [block_out q (mt (H.mul_mem_cancel_right hb).mp ha), block_out q ha, zero_mul]

private theorem block_rule (a : ComplexGL n) {b} (hb : b ∈ E) :
    block q (a * b) = block q a * block q b + block q (a * D.g) * block q (D.g⁻¹ * b) := by
  have hg := D.mul_iff (E.inv_mem D.g_mem) hb
  have hgn : D.g⁻¹ ∉ H := mt H.inv_mem_iff.mp D.outside
  by_cases h : b ∈ H
  · rw [block_out q (show D.g⁻¹ * b ∉ H by simp [hg, hgn, h]), mul_zero, add_zero]
    exact block_mul q a h
  · rw [block_out q h, mul_zero, zero_add, ← block_mul q _ (show D.g⁻¹ * b ∈ H by simp [hg, hgn, h])]
    simp [mul_assoc]

private def blocks (x : ComplexGL n) : Matrix (Both m) (Both m) ℂ :=
  fromBlocks (block q x) (block q (x * D.g)) (block q (D.g⁻¹ * x)) (block q (D.g⁻¹ * x * D.g))

private theorem blocks_one : D.blocks q 1 = 1 := by
  have h₀ : block q 1 = 1 := by
    rw [block_in q H.one_mem, show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one]
    exact fromBlocks_one
  simp [blocks, block_out q D.outside, block_out q (show D.g⁻¹ ∉ H by simpa using D.outside), h₀]

private theorem blocks_mul (x y : E) : D.blocks q (x.val * y.val) = D.blocks q x.val * D.blocks q y.val := by
  unfold blocks
  rw [fromBlocks_multiply, fromBlocks_inj]
  refine ⟨D.block_rule q _ y.property, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using D.block_rule q x.val (E.mul_mem y.property D.g_mem)
  · simpa only [mul_assoc] using D.block_rule q (D.g⁻¹ * x.val) y.property
  · simpa only [mul_assoc] using D.block_rule q (D.g⁻¹ * x.val) (E.mul_mem y.property D.g_mem)

/-- Induction from the subgroup of index two, after adding a trivial line.
    The line detects the other coset even if the original matrix size is zero. -/
def induce : E →* ComplexGL ((m + 1) + (m + 1)) :=
  let f : E →* Matrix (Both m) (Both m) ℂ :=
    ⟨⟨fun x => D.blocks q x.val, D.blocks_one q⟩, D.blocks_mul q⟩
  ((reindexAlgEquiv ℂ ℂ (number m)).toMonoidHom.comp f).toHomUnits

private theorem block_poly (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j))
    (i j : Slot m) : ∃ p : MvPolynomial (Bool × Fin n × Fin n) ℂ,
      ∀ x ∈ H, MvPolynomial.eval (matrixCoords x) p = block q x i j := by
  rcases i with i | i <;> rcases j with j | j
  · obtain ⟨p, hp⟩ := hq i j
    refine ⟨p, fun x hx => ?_⟩
    rw [block_in q hx]
    exact hp ⟨x, hx⟩
  · exact ⟨0, fun x hx => by rw [block_in q hx, map_zero]; rfl⟩
  · exact ⟨0, fun x hx => by rw [block_in q hx, map_zero]; rfl⟩
  · exact ⟨MvPolynomial.C ((1 : Matrix (Fin 1) (Fin 1) ℂ) i j), fun x hx => by
      rw [block_in q hx, MvPolynomial.eval_C]; rfl⟩

include D in
private theorem block_regular (ha : Algebraic H)
    (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j))
    {a b} (ha' : a ∈ E) (hb : b ∈ E) (i j : Slot m) :
    MatrixRegular E (fun x => block q (a * x.val * b) i j) := by
  obtain ⟨p, hp⟩ := block_poly q hq i j
  obtain ⟨r, hr⟩ := matrixCoords_translate a b p
  have hm (x : E) : a * x.val * b ∈ H ↔ (x.val ∈ H ↔ (a ∈ H ↔ b ∈ H)) := by
    rw [D.mul_iff (E.mul_mem ha' x.property) hb, D.mul_iff ha' x.property]
    tauto
  have hn (x : E) (hx : x.val * D.g⁻¹ ∈ H) : x.val ∉ H := by
    intro h
    exact D.outside (H.inv_mem_iff.mp ((H.mul_mem_cancel_left h).mp hx))
  by_cases h : a ∈ H ↔ b ∈ H
  · refine MatrixRegular.of_cosets ha D.outside D.mem _ r 0 ?_ ?_
    · exact fun x hx => (hr _).trans (hp _ ((hm x).mpr (iff_of_true hx h)))
    · intro x hx
      rw [map_zero, block_out q (show a * x.val * b ∉ H by simp [hm, h, hn x hx])]
      rfl
  · refine MatrixRegular.of_cosets ha D.outside D.mem _ 0 r ?_ ?_
    · intro x hx
      rw [map_zero, block_out q (show a * x.val * b ∉ H by simp [hm, h, hx])]
      rfl
    · exact fun x hx => (hr _).trans (hp _ ((hm x).mpr (iff_of_false (hn x hx) h)))

private theorem induce_val (x : E) :
    (D.induce q x).val = reindexAlgEquiv ℂ ℂ (number m) (D.blocks q x.val) := rfl

/-- Regularity of induction, with polynomials in the original matrix and inverse entries. -/
theorem induce_regular (ha : Algebraic H)
    (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j)) (i j) :
    MatrixRegular E (fun x => (D.induce q x).val i j) := by
  change MatrixRegular E (fun x => D.blocks q x.val ((number m).symm i) ((number m).symm j))
  rcases (number m).symm i with i | i <;> rcases (number m).symm j with j | j
  · simpa only [one_mul, mul_one] using! D.block_regular q ha hq E.one_mem E.one_mem i j
  · simpa only [one_mul] using! D.block_regular q ha hq E.one_mem D.g_mem i j
  · simpa only [mul_one] using! D.block_regular q ha hq (E.inv_mem D.g_mem) E.one_mem i j
  · exact D.block_regular q ha hq (E.inv_mem D.g_mem) D.g_mem i j

/-- The induced representation on the ordinary subgroup. -/
def ordinary := (D.induce q).comp (Subgroup.inclusion D.le)

/-- Indices for the original representation in the upper left block. -/
def first (i : Fin m) : Fin ((m + 1) + (m + 1)) := (number m) (.inl (.inl i))

theorem ordinary_apply (x : H) (i j : Fin m) :
    (D.ordinary q x).val (first i) (first j) = (q x).val i j := by
  change D.blocks q x.val ((number m).symm (first i)) ((number m).symm (first j)) = _
  unfold first blocks
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, block_in q x.property]
  rfl

private theorem diagonal (x : H) : D.blocks q x.val =
    fromBlocks (fromBlocks (q x).val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
      (block q (D.g⁻¹ * x.val * D.g)) := by
  have hx : x.val * D.g ∉ H := mt (H.mul_mem_cancel_left x.property).mp D.outside
  have hy : D.g⁻¹ * x.val ∉ H := mt (H.mul_mem_cancel_right x.property).mp
    (mt H.inv_mem_iff.mp D.outside)
  unfold blocks
  rw [block_out q hx, block_out q hy, block_in q x.property]

private theorem nilpotent_corner {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (h : IsNilpotent (fromBlocks A 0 0 B - 1)) : IsNilpotent (A - 1) := by
  have he : fromBlocks A 0 0 B - 1 = fromBlocks (A - 1) 0 0 (B - 1) := by
    rw [sub_eq_add_neg, ← fromBlocks_one (l := α) (m := β), fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  obtain ⟨k, hk⟩ := h
  rw [he, fromBlocks_diagonal_pow] at hk
  refine ⟨k, ?_⟩
  exact (fromBlocks_inj.mp (hk.trans fromBlocks_zero.symm)).1

theorem ordinary_unipotent (x : H) (hu : IsNilpotent ((D.ordinary q x).val - 1)) :
    IsNilpotent ((q x).val - 1) := by
  let e := reindexAlgEquiv ℂ ℂ (number m)
  change IsNilpotent (e (D.blocks q x.val) - 1) at hu
  have h : IsNilpotent (D.blocks q x.val - 1) := by
    simpa only [map_sub, map_one, AlgEquiv.symm_apply_apply] using hu.map e.symm
  rw [D.diagonal q x] at h
  exact nilpotent_corner _ _ (nilpotent_corner _ _ h)

theorem induce_one_mem (x : E) (hx : D.induce q x = 1) : x.val ∈ H := by
  by_contra hn
  have he : D.blocks q x.val = 1 := by
    apply (reindexAlgEquiv ℂ ℂ (number m)).injective
    rw [map_one, ← D.induce_val, hx]
    rfl
  let k : Both m := .inl (.inr 0)
  have hz := congrArg (fun A => A k k) he
  simp [blocks, k, block_out q hn] at hz

theorem ordinary_one_iff
    (hn : ∀ x : H, q x = 1 → D.g⁻¹ * x.val * D.g ∈ q.ker.map H.subtype) (x : H) :
    D.ordinary q x = 1 ↔ q x = 1 := by
  constructor
  · intro he
    apply Units.ext
    ext i j
    rw [← D.ordinary_apply, he, ← map_one (D.ordinary q), D.ordinary_apply, map_one]
  · intro he
    obtain ⟨y, hy, hye⟩ := hn x he
    have hb : block q (D.g⁻¹ * x.val * D.g) = 1 := by
      change y.val = _ at hye
      rw [← hye, block_in q y.property, show q y = 1 from hy]
      exact fromBlocks_one
    have hd : D.blocks q x.val = 1 := by
      rw [D.diagonal q x, hb, he, Units.val_one, fromBlocks_one, fromBlocks_one]
    apply Units.ext
    change (reindexAlgEquiv ℂ ℂ (number m)) (D.blocks q x.val) = 1
    rw [hd, map_one]

theorem induce_kernel (hn : ∀ x : H, q x = 1 → D.g⁻¹ * x.val * D.g ∈ q.ker.map H.subtype) :
    (D.induce q).ker.map E.subtype = q.ker.map H.subtype := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z : H := ⟨x.val, D.induce_one_mem q x hx⟩
    exact ⟨z, (D.ordinary_one_iff q hn z).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Subgroup.inclusion D.le x, (D.ordinary_one_iff q hn x).mpr hx, rfl⟩

end TwoCosets
end Langlands.Stabilization.StandardModel
