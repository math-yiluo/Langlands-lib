import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalLattice
import Langlands.TraceFormula.Ordinary.LocalTrace.CompactCentralDual
import Langlands.HarmonicAnalysis.TorusFourierDecay

/-! # Character coordinates of the split diagonal subgroup of SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix (det_fin_two)
open Langlands.HarmonicAnalysis.TorusFourier
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NormedField F]

/-- The diagonal element with first diagonal entry `a`. -/
def diagUnit (a : Fˣ) : diagonal F :=
  ⟨⟨!![(a : F), 0; 0, (↑a⁻¹ : F)], by simp [det_fin_two]⟩, by exact ⟨rfl, rfl⟩⟩

private theorem diag_det (m : diagonal F) : m.val 0 0 * m.val 1 1 = 1 := by
  have h := m.val.property
  rw [det_fin_two, m.property.1, zero_mul, sub_zero] at h
  exact h

private def entry (m : diagonal F) : Fˣ :=
  ⟨m.val 0 0, m.val 1 1, diag_det m, (mul_comm _ _).trans (diag_det m)⟩

/-- The multiplicative group of the field in the matrix topology of the diagonal Levi. -/
def diagonalEquiv : Fˣ ≃ₜ* diagonal F where
  toFun := diagUnit
  invFun := entry
  left_inv a := Units.ext rfl
  right_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact m.property.1.symm
    · exact m.property.2.symm
    · rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change (diagUnit (a * b)).val.val = (diagUnit a).val.val * (diagUnit b).val.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  continuous_toFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact Units.continuous_val
    · exact continuous_const
    · exact continuous_const
    · exact Units.continuous_val.comp continuous_inv
  continuous_invFun := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    change Continuous fun m : diagonal F => m.val 0 0
    fun_prop

namespace Uniformizer

variable [IsUltrametricDist F] (π : Uniformizer F)

/-- Lattice and compact coordinates on the matrix subgroup. -/
def diagonalSplit : Multiplicative ℤ × normOne F ≃ₜ* diagonal F :=
  π.split.trans diagonalEquiv

def point (n : ℤ) (u : normOne F) : diagonal F :=
  π.diagonalSplit (Multiplicative.ofAdd n, u)

theorem point_mul (n m : ℤ) (u v : normOne F) :
    π.point (n + m) (u * v) = π.point n u * π.point m v :=
  map_mul π.diagonalSplit (Multiplicative.ofAdd n, u) (Multiplicative.ofAdd m, v)

theorem point_surjective (x : diagonal F) : ∃ n u, π.point n u = x := by
  obtain ⟨⟨n, u⟩, h⟩ := π.diagonalSplit.surjective x
  exact ⟨n.toAdd, u, h⟩

theorem continuous_point (n : ℤ) : Continuous (π.point n) :=
  π.diagonalSplit.continuous.comp (continuous_const.prodMk continuous_id)

/-- Inclusion of the compact unit coordinate into the Levi. -/
def embedUnits : normOne F →ₜ* diagonal F where
  toFun := π.point 0
  map_one' := map_one π.diagonalSplit
  map_mul' u v := π.point_mul 0 0 u v
  continuous_toFun := π.continuous_point 0

theorem embedUnits_injective : Function.Injective π.embedUnits :=
  fun _ _ h => (Prod.mk.inj (π.diagonalSplit.injective h)).2

theorem height_point (n : ℤ) (u : normOne F) :
    height F (π.point n u) = -(n : ℝ) * π.step := by
  change Real.log ‖(↑(π.val ^ n * u.val) : F)‖ = _
  rw [π.log_norm, π.ord_mul, π.ord_zpow, π.ord_normOne, add_zero]

/-- The character with compact part `τ` and value `(z ())⁻¹` at the uniformizer. -/
def twist (τ : PontryaginDual (normOne F)) (z : Unit → Circle) :
    PontryaginDual (diagonal F) where
  toFun x := τ (π.diagonalSplit.symm x).2 * (z () ^ (π.diagonalSplit.symm x).1.toAdd)⁻¹
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [map_mul, Prod.snd_mul, Prod.fst_mul, toAdd_mul, zpow_add, mul_inv_rev]
    ac_rfl
  continuous_toFun := by
    have h := (continuous_of_discreteTopology
      (f := fun n : Multiplicative ℤ => (z () ^ n.toAdd)⁻¹)).comp
        π.diagonalSplit.symm.continuous.fst
    exact (τ.continuous.comp π.diagonalSplit.symm.continuous.snd).mul h

theorem twist_point (τ : PontryaginDual (normOne F)) (z : Unit → Circle)
    (n : ℤ) (u : normOne F) :
    π.twist τ z (π.point n u) = τ u * (z () ^ n)⁻¹ := by
  change τ (π.diagonalSplit.symm (π.diagonalSplit _)).2 *
    (z () ^ (π.diagonalSplit.symm (π.diagonalSplit _)).1.toAdd)⁻¹ = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem twist_fourier (τ : PontryaginDual (normOne F)) (z : Unit → Circle)
    (n : Unit → ℤ) (u : normOne F) :
    (π.twist τ z (π.point (n ()) u) : ℂ) = τ u * conj (torusCharacter n z) := by
  rw [π.twist_point, Circle.coe_mul, Circle.coe_inv_eq_conj]
  simp [torusCharacter]

def restrictUnits (χ : PontryaginDual (diagonal F)) : PontryaginDual (normOne F) where
  toFun u := χ (π.point 0 u)
  map_one' := by change χ (π.diagonalSplit 1) = 1; simp
  map_mul' u v := by rw [← zero_add (0 : ℤ), π.point_mul, map_mul, zero_add]
  continuous_toFun := χ.continuous.comp (π.continuous_point 0)

theorem character_point (χ : PontryaginDual (diagonal F)) (n : ℤ) (u : normOne F) :
    χ (π.point n u) = χ (π.point 0 u) * χ (π.point 1 1) ^ n := by
  have h : π.point 1 1 ^ n = π.point n 1 := by
    unfold point
    rw [← map_zpow]
    simp [← ofAdd_zsmul]
  rw [← map_zpow, h, ← map_mul, ← π.point_mul, zero_add, mul_one]

variable (Z : Subgroup (normOne F)) (ζ : Z →* Circle)

/-- Fixed central character on the embedded subgroup of compact units. -/
abbrev Fibre := {χ : PontryaginDual (diagonal F) // ∀ c : Z, χ (π.point 0 c.val) = ζ c}

/-- Every character with this restriction occurs once in the product parametrization. -/
def characters : CompactTorus.Param Z ζ × (Unit → Circle) ≃ π.Fibre Z ζ where
  toFun p := ⟨π.twist p.1.val p.2, fun c => by rw [π.twist_point, p.1.property]; simp⟩
  invFun χ := (⟨π.restrictUnits χ.val, χ.property⟩, fun _ => (χ.val (π.point 1 1))⁻¹)
  left_inv := by
    rintro ⟨τ, z⟩
    apply Prod.ext
    · apply Subtype.ext
      apply ContinuousMonoidHom.ext
      intro u
      change π.twist τ.val z (π.point 0 u) = τ.val u
      simp [π.twist_point]
    · funext i
      cases i
      change (π.twist τ.val z (π.point 1 1))⁻¹ = z ()
      simp [π.twist_point]
  right_inv := by
    intro χ
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨n, u, rfl⟩ := π.point_surjective x
    change π.twist (π.restrictUnits χ.val) (fun _ => (χ.val (π.point 1 1))⁻¹)
      (π.point n u) = χ.val (π.point n u)
    rw [π.twist_point, inv_zpow, inv_inv, π.character_point χ.val n u]
    rfl

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
