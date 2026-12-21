import Langlands.Stabilization.StandardModel.TwoCosets
import Langlands.Stabilization.StandardModel.MatrixImage
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The ordinary subgroup of an induced matrix image -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

variable {n m : ℕ} {H E : Subgroup (ComplexGL n)}

theorem MatrixRegular.restrict {f : E → ℂ} (hf : MatrixRegular E f) (h : H ≤ E) :
    MatrixRegular H (fun x => f (Subgroup.inclusion h x)) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun x => hp (Subgroup.inclusion h x)⟩

theorem MatrixRegular.continuous {f : H → ℂ} (hf : MatrixRegular H f) : Continuous f := by
  obtain ⟨p, hp⟩ := hf
  have hc : Continuous fun x : H => matrixCoords x.val := by
    apply continuous_pi
    rintro ⟨b, i, j⟩
    cases b
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_elem i j
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
  exact ((MvPolynomial.continuous_eval p).comp hc).congr hp

theorem MatrixRegular.neutral_range (hc : neutral H = H) (q : H →* ComplexGL m)
    (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j)) : neutral q.range = q.range := by
  have hv : Continuous (fun x => (q x).val) := continuous_matrix fun i j => (hq i j).continuous
  have hf : Continuous q := by
    refine Units.continuous_iff.mpr ⟨hv, ?_⟩
    simp_rw [← map_inv]
    exact hv.comp continuous_inv
  have hr : Continuous q.rangeRestrict := hf.subtype_mk _
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨x, rfl⟩
    have hx : x.val ∈ neutral H := hc.symm ▸ x.property
    obtain ⟨y, hy, he⟩ := hx
    have hm := hr.mapsTo_connectedComponent 1 hy
    rw [map_one] at hm
    exact ⟨q.rangeRestrict y, hm, congrArg q (Subtype.ext he)⟩

namespace TwoCosets

variable (D : TwoCosets H E) (q : H →* ComplexGL m)

/-- Projection to the first matrix block of the ordinary image of the induced representation. -/
def firstBlock : (D.ordinary q).range →* ComplexGL m :=
  let f : (D.ordinary q).range → Matrix (Fin m) (Fin m) ℂ := fun x =>
    x.val.val.submatrix first first
  have hf (x : H) : f ((D.ordinary q).rangeRestrict x) = (q x).val :=
    Matrix.ext (D.ordinary_apply q x)
  let F : (D.ordinary q).range →* Matrix (Fin m) (Fin m) ℂ := {
    toFun := f
    map_one' := by simpa using hf 1
    map_mul' := by
      intro x y
      obtain ⟨x, rfl⟩ := (D.ordinary q).rangeRestrict_surjective x
      obtain ⟨y, rfl⟩ := (D.ordinary q).rangeRestrict_surjective y
      rw [← map_mul, hf, hf, hf, map_mul]
      rfl }
  F.toHomUnits

theorem firstBlock_apply (x : H) : D.firstBlock q ((D.ordinary q).rangeRestrict x) = q x :=
  Units.ext (Matrix.ext (D.ordinary_apply q x))

theorem firstBlock_regular (i j) :
    MatrixRegular (D.ordinary q).range (fun x => (D.firstBlock q x).val i j) := by
  refine ⟨MvPolynomial.X (true, first i, first j), fun x => ?_⟩
  rw [MvPolynomial.eval_X]
  rfl

theorem ordinary_connected (ha : Algebraic H) (hc : neutral H = H)
    (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j)) :
    neutral (D.ordinary q).range = (D.ordinary q).range :=
  MatrixRegular.neutral_range hc _ (fun i j => (D.induce_regular q ha hq i j).restrict D.le)

/-- Reductivity descends to the ordinary image. On that image the first block
    projection is regular and faithful and preserves unipotence. -/
theorem ordinary_reductive (ha : Algebraic H)
    (hq : ∀ i j, MatrixRegular H (fun x => (q x).val i j)) (hr : Reductive q.range)
    (hn : ∀ x : H, q x = 1 → D.g⁻¹ * x.val * D.g ∈ q.ker.map H.subtype) :
    Reductive (D.ordinary q).range := by
  refine ⟨ha.range _ (fun i j => (D.induce_regular q ha hq i j).restrict D.le), ?_⟩
  intro U hu hua huc hun hnil
  let p := (D.firstBlock q).comp (Subgroup.inclusion hu)
  have hp (i j) : MatrixRegular U (fun x => (p x).val i j) :=
    (D.firstBlock_regular q i j).restrict hu
  have proj (x : U) (t : H) (h : D.ordinary q t = x.val) : p x = q t := by
    change D.firstBlock q (Subgroup.inclusion hu x) = _
    rw [show Subgroup.inclusion hu x = (D.ordinary q).rangeRestrict t from Subtype.ext h.symm]
    exact D.firstBlock_apply q t
  have hbot : p.range = ⊥ := by
    refine hr.2 _ ?_ (hua.range p hp) (MatrixRegular.neutral_range huc p hp) ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hu x.property
      exact ⟨t, (proj x t ht).symm⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hu x.property
      refine ⟨⟨_, hun _ ⟨s, rfl⟩ _ x.property⟩, ?_⟩
      rw [proj x t ht, ← map_inv q, ← map_mul q, ← map_mul q]
      apply proj
      rw [map_mul, map_inv, map_mul, ht]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hu x.property
      rw [proj x t ht]
      apply D.ordinary_unipotent
      rw [ht]
      exact hnil _ x.property
  apply eq_bot_iff.mpr
  intro u h
  let x : U := ⟨u, h⟩
  obtain ⟨t, ht⟩ := hu h
  have ht' : q t ∈ p.range := ⟨x, proj x t ht⟩
  rw [hbot] at ht'
  exact Subgroup.mem_bot.mpr (ht.symm.trans ((D.ordinary_one_iff q hn t).mpr ht'))

/-- The full induced image is the union of the ordinary image and its translate. -/
theorem range_pair (y) : y ∈ (D.induce q).range ↔ y ∈ (D.ordinary q).range ∨
    y * (D.induce q ⟨D.g, D.g_mem⟩)⁻¹ ∈ (D.ordinary q).range := by
  let t : E := ⟨D.g, D.g_mem⟩
  constructor
  · rintro ⟨x, rfl⟩
    rcases (D.mem _).mp x.property with h | h
    · exact .inl ⟨⟨x.val, h⟩, rfl⟩
    · exact .inr ⟨⟨_, h⟩, (show D.induce q (x * t⁻¹) = _ by rw [map_mul, map_inv])⟩
  · rintro (⟨x, rfl⟩ | ⟨x, hx⟩)
    · exact ⟨Subgroup.inclusion D.le x, rfl⟩
    · refine ⟨Subgroup.inclusion D.le x * t, ?_⟩
      rw [map_mul, ← eq_mul_inv_iff_mul_eq]
      exact hx

end TwoCosets
end Langlands.Stabilization.StandardModel
