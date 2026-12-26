import Langlands.Stabilization.StandardModel.PlaneBlocks
import Mathlib.Analysis.Complex.Convex

/-! # Determinant signs and the identity component in isotropic coordinates -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization

universe u v i

namespace ParameterImage.PlaneBlocks

variable {I : Type i} [Fintype I] {D : Signs I}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} (M : PlaneBlocks D ψ)

private def sign (b : Bit) : ℂ := if b = 0 then 1 else -1

private theorem cases_bit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

private theorem sign_inj : Function.Injective sign := by
  intro a b
  rcases cases_bit a with rfl | rfl <;> rcases cases_bit b with rfl | rfl <;>
    norm_num [sign]

private theorem sign_add (a b : Bit) : sign (a + b) = sign a * sign b := by
  rcases cases_bit a with rfl | rfl <;> rcases cases_bit b with rfl | rfl <;>
    simp [sign, show (1 : Bit) + 1 = 0 by decide]

private theorem det_matrix (z : {i // D.mult i = 2} → ℂˣ) (a : D.raw) (i : I) :
    (multiplicityMatrix D z a i).det = sign (a.val i) := by
  by_cases hi : D.mult i = 2 <;> by_cases ha : a.val i = 0 <;>
    simp [multiplicityMatrix, hi, ha, sign, Matrix.det_fin_two]

private theorem form (g : ψ.centralizer) : ∃ a : D.raw, ∃ z,
    ∀ i, M.block i g = multiplicityMatrix D z a i := by
  have h : (fun i => M.block i g) ∈ Set.range (fun x i => M.block i x) := ⟨g, rfl⟩
  rw [M.matrices] at h
  obtain ⟨z, a, e⟩ := h
  exact ⟨a, z, fun i => congrFun e.symm i⟩

private theorem realize (z : {i // D.mult i = 2} → ℂˣ) (a : D.raw) :
    ∃ g, ∀ i, M.block i g = multiplicityMatrix D z a i := by
  have h : multiplicityMatrix D z a ∈ Set.range (fun x i => M.block i x) := by
    rw [M.matrices]
    exact ⟨z, a, rfl⟩
  obtain ⟨g, e⟩ := h
  exact ⟨g, fun i => congrFun e i⟩

private def bits (g : ψ.centralizer) : D.raw := (M.form g).choose

private theorem bits_spec (g : ψ.centralizer) (i : I) :
    (M.block i g).det = sign ((M.bits g).val i) := by
  obtain ⟨z, e⟩ := (M.form g).choose_spec
  rw [e i, det_matrix]
  rfl

private def signs : ψ.centralizer →* Multiplicative D.raw where
  toFun g := Multiplicative.ofAdd (M.bits g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    apply sign_inj
    change sign ((M.bits 1).val i) = sign 0
    rw [← M.bits_spec, map_one, Matrix.det_one]
    simp [sign]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    apply sign_inj
    change sign ((M.bits (g * h)).val i) = sign ((M.bits g).val i + (M.bits h).val i)
    rw [sign_add, ← M.bits_spec, ← M.bits_spec, ← M.bits_spec, map_mul, Matrix.det_mul]

private theorem read_signs (g : ψ.centralizer) (z : {i // D.mult i = 2} → ℂˣ) (a : D.raw)
    (e : ∀ i, M.block i g = multiplicityMatrix D z a i) : M.signs g = Multiplicative.ofAdd a := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  apply sign_inj
  change sign ((M.bits g).val i) = sign (a.val i)
  rw [← M.bits_spec, e i, det_matrix]

private theorem onto : Function.Surjective M.signs := by
  intro b
  obtain ⟨g, e⟩ := M.realize 1 b.toAdd
  exact ⟨g, M.read_signs g 1 b.toAdd e⟩

private theorem rotations_mul (z w : {i // D.mult i = 2} → ℂˣ) (i : I) :
    multiplicityMatrix D (z * w) 0 i =
      multiplicityMatrix D z 0 i * multiplicityMatrix D w 0 i := by
  by_cases hi : D.mult i = 2 <;>
    simp [multiplicityMatrix, hi, mul_comm]

private def turn : ({i // D.mult i = 2} → ℂˣ) →* ψ.centralizer where
  toFun z := (M.realize z 0).choose
  map_one' := by
    apply M.embedding.injective
    funext i
    change M.block i (M.realize 1 0).choose = M.block i 1
    rw [(M.realize 1 0).choose_spec, map_one]
    by_cases hi : D.mult i = 2 <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [multiplicityMatrix, hi]
  map_mul' z w := by
    apply M.embedding.injective
    funext i
    change M.block i (M.realize (z * w) 0).choose =
      M.block i ((M.realize z 0).choose * (M.realize w 0).choose)
    rw [map_mul, (M.realize (z * w) 0).choose_spec, (M.realize z 0).choose_spec,
      (M.realize w 0).choose_spec, rotations_mul]

private theorem turn_spec (z : {i // D.mult i = 2} → ℂˣ) (i : I) :
    M.block i (M.turn z) = multiplicityMatrix D z 0 i := (M.realize z 0).choose_spec i

private theorem turn_inj : Function.Injective M.turn := by
  intro z w h
  funext i
  have e := congrArg (fun g => M.block i.val g 0 0) h
  apply Units.ext
  simpa [M.turn_spec, multiplicityMatrix, i.property] using e

private theorem turn_cont : Continuous M.turn := by
  rw [M.embedding.continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun z => M.block i (M.turn z))
  simp_rw [M.turn_spec]
  by_cases hi : D.mult i = 2
  · apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k <;> simp [multiplicityMatrix, hi] <;>
      fun_prop (disch := exact fun _ => Units.ne_zero _)
  · simp [multiplicityMatrix, hi]
    exact continuous_const

private theorem turn_image : M.turn.range = M.signs.ker := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact M.read_signs _ z 0 (M.turn_spec z)
  · intro hg
    obtain ⟨a, z, e⟩ := M.form g
    have ha : a = 0 := Multiplicative.ofAdd.injective ((M.read_signs g z a e).symm.trans hg)
    subst a
    exact ⟨z, M.embedding.injective (funext fun i => (M.turn_spec z i).trans (e i).symm)⟩

private theorem kernel : M.signs.ker = Subgroup.connectedComponentOfOne ψ.centralizer := by
  apply le_antisymm
  · rw [← M.turn_image]
    rintro _ ⟨z, rfl⟩
    exact (isPreconnected_range M.turn_cont).subset_connectedComponent
      ⟨1, M.turn.map_one⟩ ⟨z, rfl⟩
  · intro g hg
    change g ∈ connectedComponent (1 : ψ.centralizer) at hg
    change M.signs g = 1
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    funext i
    apply sign_inj
    change sign ((M.bits g).val i) = sign 0
    rw [← M.bits_spec]
    let f := fun x => (M.block i x).det
    have hf : Continuous f := ((continuous_apply i).comp M.embedding.continuous).matrix_det
    have hs : (f '' connectedComponent (1 : ψ.centralizer)).Finite := by
      apply ((Set.finite_singleton (-1 : ℂ)).insert 1).subset
      rintro _ ⟨x, _, rfl⟩
      simp only [f, M.bits_spec, sign]
      split <;> simp
    have hd := (isPreconnected_connectedComponent.image f hf.continuousOn).isDiscrete_iff_subsingleton.mp
      hs.isDiscrete
    have h : f g = f 1 := hd ⟨g, hg, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩
    exact h.trans (by simp [f, sign])

private theorem turn_action (g : ψ.centralizer) (z : {i // D.mult i = 2} → ℂˣ) :
    g * M.turn z = M.turn (fun i => if (M.signs g).toAdd.val i.val = 1 then
      (z i)⁻¹ else z i) * g := by
  obtain ⟨a, w, e⟩ := M.form g
  rw [M.read_signs g w a e]
  apply M.embedding.injective
  funext i
  change M.block i (g * M.turn z) = M.block i (M.turn _ * g)
  rw [map_mul, map_mul, M.turn_spec, M.turn_spec, e]
  by_cases hi : D.mult i = 2 <;> rcases cases_bit (a.val i) with ha | ha <;>
    simp [multiplicityMatrix, hi, ha, mul_comm]

include M in
private theorem scalar_sign (i : I) : (minusMatrix D i).det = sign (D.z i) := by
  obtain ⟨hg, hm | hm⟩ := M.shape i <;>
    simp [minusMatrix, Signs.z, Signs.Active, hg, hm, sign, Matrix.det_fin_two,
      show (2 : Bit) = 0 by decide]

private theorem scalar_bits (g : ψ.centralizer) (h : g.val = -1) :
    (M.signs g).toAdd.val = D.z := by
  funext i
  apply sign_inj
  change sign ((M.bits g).val i) = sign (D.z i)
  rw [← M.bits_spec, (M.minus g).mp h, M.scalar_sign]

include M in
private theorem scalar_exists (h : D.z ∈ D.raw) : ∃ g ∈ ψ.scalars, g.val = -1 := by
  obtain ⟨g, e⟩ := M.realize (fun _ => -1) ⟨D.z, h⟩
  have hn : g.val = -1 := by
    apply (M.minus g).mpr
    intro i
    rw [e]
    obtain ⟨hg, hm | hm⟩ := M.shape i <;>
      ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [multiplicityMatrix, minusMatrix, Signs.z, Signs.Active, hg, hm,
        show (2 : Bit) = 0 by decide]
  refine ⟨g, ⟨g.property.1, ?_⟩, hn⟩
  intro x _
  apply Prod.ext
  · let t : Endoscopy.Parameter.ComplexGL L.n := x.1
    change t * g.val = g.val * t
    rw [hn, mul_neg, neg_mul, mul_one, one_mul]
  · change x.2 * 1 = 1 * x.2
    rw [one_mul, mul_one]

include M in
private theorem scalar_finite : Finite ψ.scalars := by
  let f : ψ.scalars → Bool := fun x => decide (x.val.val = 1)
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have hxy : x.val.val = 1 ↔ y.val.val = 1 := by simpa [f] using h
  by_cases hx : x.val.val = 1
  · have hy : y.val.val = 1 := hxy.mp hx
    exact hx.trans hy.symm
  · have hy : y.val.val ≠ 1 := mt hxy.mpr hx
    exact ((M.fixed _ x.property).resolve_left hx).trans
      ((M.fixed _ y.property).resolve_left hy).symm

private def determinants : Determinants D ψ where
  det := M.signs
  onto := M.onto
  kernel := M.kernel
  fixed g hg := (M.fixed g hg).imp_left fun e => (congrArg M.signs
    (show g = 1 from Subtype.ext e)).trans M.signs.map_one
  neg := M.scalar_bits
  exists_neg := M.scalar_exists

private def rotations : Rotations M.determinants where
  rot := M.turn
  continuous := M.turn_cont
  injective := M.turn_inj
  image := M.turn_image
  action := M.turn_action

end ParameterImage.PlaneBlocks

theorem planeBlocks : PlaneBlocksStatement.{u,v,i} := by
  intro W _ L P _ ψ I _ D M
  exact ⟨M.scalar_finite, M.determinants, M.rotations, M.bits_spec, M.turn_spec⟩

end Langlands.Stabilization.StandardModel
