import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalDistribution
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoVolumeWeight
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Regular elements of the diagonal torus of SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Algebra

variable {F : Type*} [NormedField F]

/-- The diagonal elements having nonzero Weyl discriminant in SL₂. -/
def regularDiagonal (F : Type*) [NormedField F] : Set (diagonal F) :=
  {γ | discriminant F γ ≠ 0}

theorem discriminant_diagUnit (a : Fˣ) :
    discriminant F (diagUnit a) = -((a : F) - (↑a⁻¹ : F)) ^ 2 := by
  change 4 - Matrix.trace (diagUnit a).val.val ^ 2 = _
  rw [Matrix.trace, Fin.sum_univ_two]
  change 4 - ((a : F) + (↑a⁻¹ : F)) ^ 2 = _
  linear_combination -4 * a.val_inv

theorem diagUnit_mem_regular (a : Fˣ) :
    diagUnit a ∈ regularDiagonal F ↔ (a : F) ≠ (↑a⁻¹ : F) := by
  change discriminant F (diagUnit a) ≠ 0 ↔ _
  rw [discriminant_diagUnit]
  simp [sub_eq_zero]

theorem compl_regularDiagonal (F : Type*) [NormedField F] :
    (regularDiagonal F)ᶜ = {diagUnit (1 : Fˣ), diagUnit (-1 : Fˣ)} := by
  ext γ
  obtain ⟨a, rfl⟩ := (diagonalEquiv (F := F)).surjective γ
  change diagUnit a ∉ regularDiagonal F ↔ diagUnit a ∈ {diagUnit (1 : Fˣ), diagUnit (-1 : Fˣ)}
  have hinj : Function.Injective (diagUnit (F := F)) := diagonalEquiv.injective
  rw [diagUnit_mem_regular, not_not, Set.mem_insert_iff, Set.mem_singleton_iff,
    hinj.eq_iff, hinj.eq_iff]
  have he : (a : F) = (↑a⁻¹ : F) ↔ (a : F) ^ 2 = 1 := by
    rw [← Units.ext_iff, eq_inv_iff_mul_eq_one, Units.ext_iff, Units.val_mul, Units.val_one,
      pow_two]
  rw [he, sq_eq_one_iff]
  simp only [Units.ext_iff, Units.val_one, Units.val_neg]

theorem centralizer_regularDiagonal {γ : diagonal F} (hγ : γ ∈ regularDiagonal F) :
    Subgroup.centralizer {γ.val} = diagonal F := by
  obtain ⟨a, rfl⟩ := (diagonalEquiv (F := F)).surjective γ
  have ha := (diagUnit_mem_regular a).mp hγ
  rw [Units.val_inv_eq_inv_val] at ha
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have he (i j : Fin 2) := congrArg (fun x : SpecialLinearGroup (Fin 2) F => x.val i j) h
    have h₁ := he 0 1
    have h₂ := he 1 0
    change g.val 0 1 = 0 ∧ g.val 1 0 = 0
    change (g.val * (diagUnit a).val.val) 0 1 = ((diagUnit a).val.val * g.val) 0 1 at h₁
    change (g.val * (diagUnit a).val.val) 1 0 = ((diagUnit a).val.val * g.val) 1 0 at h₂
    simp [diagUnit, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
    constructor
    · by_contra hn
      exact ha (mul_right_cancel₀ hn (h₁.symm.trans (mul_comm _ _)))
    · by_contra hn
      exact ha (mul_right_cancel₀ hn ((mul_comm _ _).trans h₂))
  · intro hg
    obtain ⟨b, hb⟩ := (diagonalEquiv (F := F)).surjective ⟨g, hg⟩
    exact congrArg Subtype.val (show (⟨g, hg⟩ : diagonal F) * diagonalEquiv a =
        diagonalEquiv a * ⟨g, hg⟩ by rw [← hb, ← map_mul, ← map_mul, mul_comm])

end Algebra

section Haar

variable {F : Type*} [NontriviallyNormedField F]

theorem diagonal_punctured (F : Type*) [NontriviallyNormedField F] :
    (𝓝[≠] (1 : diagonal F)).NeBot := by
  constructor
  rw [ne_eq, ← isOpen_singleton_iff_punctured_nhds]
  intro h
  have hu := (diagonalEquiv (F := F)).symm.toHomeomorph.isOpenMap _ h
  have hv := (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).isOpenMap _ hu
  rw [Set.image_singleton, Set.image_singleton] at hv
  exact not_isOpen_singleton _ hv

variable [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

theorem ae_regularDiagonal : ∀ᵐ γ ∂dt, γ ∈ regularDiagonal F := by
  let := diagonal_punctured F
  rw [ae_iff]
  change dt (regularDiagonal F)ᶜ = 0
  rw [compl_regularDiagonal]
  exact (Set.finite_singleton _ |>.insert _).measure_zero dt

theorem restrict_regularDiagonal : dt.restrict (regularDiagonal F) = dt :=
  Measure.restrict_eq_self_of_ae_mem (ae_regularDiagonal dt)

theorem volumeGeometricSide_regular [IsUltrametricDist F]
    (μa : Measure ℝ) (dg : Measure (SpecialLinearGroup (Fin 2) F))
    (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
    (f₁ f₂ : SpecialLinearGroup (Fin 2) F → ℂ) :
    volumeGeometricSide F μa dg dt dq f₁ f₂ = ellipticTerm F dg f₁ f₂ -
      (1 / 2 : ℂ) * ∫ γ in regularDiagonal F, volumeOrbital F μa dq f₁ f₂ γ ∂dt := by
  rw [restrict_regularDiagonal]
  rfl

end Haar

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
