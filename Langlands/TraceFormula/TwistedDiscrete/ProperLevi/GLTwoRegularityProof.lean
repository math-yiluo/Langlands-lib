import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoRegularity

/-! # The Weyl exchange and the pinned exchange are regular -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Endoscopy.Truncation

universe u

private theorem diagonal_permute (R : CommRingCat.{u}) (v : Fin 2 → ℤ)
    (τ : Equiv.Perm (Fin 2)) :
    diagonalCocharacter (Fin 2) R v ≫
        ((groupScheme (Fin 2) R).innerIso (permPoint R τ.symm)).hom =
      diagonalCocharacter (Fin 2) R (fun i => v (τ i)) := by
  apply hom_ext_points
  intro T x
  apply (pointsEquiv (Fin 2) R T).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv,
    pointsEquiv_constantPoint_permPoint, pointsEquiv_diagonalCocharacter,
    pointsEquiv_diagonalCocharacter]
  apply Units.ext
  ext i j
  rw [permGL_symm_conj_apply, coe_diagonalUnits, coe_diagonalUnits]
  simp only [Matrix.diagonal_apply, τ.injective.eq_iff]

private theorem diagonal_pinned (R : CommRingCat.{u}) (v : Fin 2 → ℤ) :
    diagonalCocharacter (Fin 2) R v ≫ (pinnedIso R 2).hom =
      diagonalCocharacter (Fin 2) R (fun i => -v i.rev) := by
  apply hom_ext_points
  intro T x
  apply (pointsEquiv (Fin 2) R T).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_pinnedIso,
    pointsEquiv_diagonalCocharacter, pointsEquiv_diagonalCocharacter]
  apply Units.ext
  ext i j
  rw [pinnedMatrix_entry, ← map_inv, coe_diagonalUnits, coe_diagonalUnits]
  fin_cases i <;> fin_cases j <;> simp [zpow_neg]

/-- Both exchanges act by minus one on the diagonal torus modulo the scalar line. -/
theorem glTwoRegularity : GLTwoRegularityStatement.{u} := by
  intro R
  dsimp only
  have hw (v : Fin 2 → ℤ) := diagonal_permute R v (Equiv.swap 0 1)
  simp only [Equiv.symm_swap] at hw
  have hθ : diagonalLine ≤ diagonalLine.comap (swapCoordinates ∘ₗ twistTranspose - 1) := by
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    change (swapCoordinates ∘ₗ twistTranspose - 1) ![1, 1] ∈ diagonalLine
    convert mem_diagonalLine (-2) using 1
    ext i
    fin_cases i <;> norm_num [swapCoordinates, twistTranspose]
  have hc : diagonalLine ≤ diagonalLine.comap (twistTranspose - 1) := by
    intro v hv
    exact diagonalLine.sub_mem (diagonalLine.neg_mem hv) hv
  refine ⟨⟨?_, _, quotientDet_swap_sub_one⟩,
    ⟨?_, hθ, quotientDet_swap_twist_sub_one hθ⟩, ⟨?_, hc, quotientDet_twist_sub_one hc⟩⟩
  · intro v
    refine ⟨_, hw v, ?_⟩
    ext i
    fin_cases i <;> simp [swapCoordinates]
  · intro v
    refine ⟨_, diagonal_pinned R v, ?_⟩
    ext i
    fin_cases i <;> simp [swapCoordinates, twistTranspose]
  · intro v
    rw [Iso.trans_hom, ← Category.assoc, diagonal_pinned, hw]
    refine ⟨_, rfl, ?_⟩
    ext i
    fin_cases i <;> simp [twistTranspose]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
