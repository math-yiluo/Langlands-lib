import Langlands.BaseChange.RegularCyclicBasis
import Langlands.Group.GL.IntegralSubgroup
import Langlands.TraceFormula.UnitDiscriminantCosetProof
import Langlands.TraceFormula.UnitTwistedOrbitalCoset
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Conjugates into `GL_n(O)` of an integral matrix with separable integral characteristic polynomial

Let `O` be a local subring of a commutative ring `F` and `γ ∈ GL_n(O)` whose characteristic
polynomial, computed over `O`, is separable.  Every `x ∈ GL_n(F)` with `x⁻¹ γ x ∈ GL_n(O)` is
`c k` with `c` commuting with `γ` and `k ∈ GL_n(O)`.  See `IntegralCentralizerCoset.md`.
-/

noncomputable section

open Matrix Polynomial
open Langlands.BaseChange Langlands.GeneralLinearGroup

namespace Langlands.TraceFormula

section Integral

variable {F : Type*} [CommRing F] (O : Subring F) [IsLocalRing O] {n : ℕ}

/-- The matrix over `O` of a matrix with entries in `O`. -/
def integralMatrixOf (g : Matrix (Fin n) (Fin n) F) (hg : ∀ i j, g i j ∈ O) :
    Matrix (Fin n) (Fin n) O :=
  Matrix.of fun i j => ⟨g i j, hg i j⟩

omit [IsLocalRing O] in
theorem integralMatrixOf_map (g : Matrix (Fin n) (Fin n) F) (hg : ∀ i j, g i j ∈ O) :
    (integralMatrixOf O g hg).map O.subtype = g := by
  ext i j
  rfl

/-- Two matrices of `GL_n(O)` with the same characteristic polynomial, separable over `O`,
are conjugate by an element of `GL_n(O)`. -/
theorem exists_integral_conjugator {x y : GL (Fin n) F}
    (hx : x ∈ integralSubgroup (Fin n) O) (hy : y ∈ integralSubgroup (Fin n) O)
    (hp : (x : Matrix (Fin n) (Fin n) F).charpoly = (y : Matrix (Fin n) (Fin n) F).charpoly)
    (hs : (integralMatrixOf O (x : Matrix (Fin n) (Fin n) F) hx.1).charpoly.Separable) :
    ∃ z ∈ integralSubgroup (Fin n) O, z⁻¹ * x * z = y := by
  let A := integralMatrixOf O (x : Matrix (Fin n) (Fin n) F) hx.1
  let B := integralMatrixOf O (y : Matrix (Fin n) (Fin n) F) hy.1
  let f := O.subtype
  have hA : A.map f = x := integralMatrixOf_map O _ _
  have hB : B.map f = y := integralMatrixOf_map O _ _
  have hAB : A.charpoly = B.charpoly := by
    apply Polynomial.map_injective f Subtype.val_injective
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hA, hB, hp]
  have hsepA : (A.map (IsLocalRing.residue _)).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    exact hs.map
  have hsepB : (B.map (IsLocalRing.residue _)).charpoly.Separable := by
    rw [Matrix.charpoly_map, ← hAB]
    exact hs.map
  obtain ⟨a, ha⟩ := exists_isUnit_cyclicBasisMatrix_of_residue A hsepA
  obtain ⟨b, hb⟩ := exists_isUnit_cyclicBasisMatrix_of_residue B hsepB
  let z₀ := ha.unit * hb.unit⁻¹
  let z : GL (Fin n) F := Matrix.GeneralLinearGroup.map f z₀
  have hz : z ∈ integralSubgroup (Fin n) O := by
    rw [mem_integralSubgroup]
    exact ⟨fun i j => (z₀ i j).property, fun i j => (z₀⁻¹ i j).property⟩
  refine ⟨z, hz, ?_⟩
  have hconj : (x : Matrix (Fin n) (Fin n) F) * z = z * y := by
    change x.val * z₀.val.map f = z₀.val.map f * y.val
    have h := congrArg f.mapMatrix (cyclicBasis_conjugator ha hb hAB)
    simpa only [map_mul, RingHom.mapMatrix_apply, hA, hB, z₀] using h
  have hconj' : x * z = z * y := Units.ext hconj
  rw [mul_assoc, hconj', ← mul_assoc, inv_mul_cancel, one_mul]

/-- Conjugates into `GL_n(O)` of `γ ∈ GL_n(O)` with separable characteristic polynomial over
`O` lie in `Z(γ) GL_n(O)`. -/
theorem isTwistedCosetCondition_integral {γ : GL (Fin n) F}
    (hγ : γ ∈ integralSubgroup (Fin n) O)
    (hs : (integralMatrixOf O (γ : Matrix (Fin n) (Fin n) F) hγ.1).charpoly.Separable) :
    IsTwistedCosetCondition (MonoidHom.id (GL (Fin n) F)) γ (integralSubgroup (Fin n) O) := by
  intro x hx
  have hx' : x⁻¹ * γ * x ∈ integralSubgroup (Fin n) O := hx
  have hp : (γ : Matrix (Fin n) (Fin n) F).charpoly =
      ((x⁻¹ * γ * x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).charpoly := by
    rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact (Matrix.charpoly_units_conj' x _).symm
  obtain ⟨z, hz, hzx⟩ := exists_integral_conjugator O hγ hx' hp hs
  refine ⟨x * z⁻¹, ?_, z, hz, by group⟩
  rw [mem_twistedCentralizer, MonoidHom.id_apply]
  calc (x * z⁻¹)⁻¹ * γ * (x * z⁻¹) = z * (x⁻¹ * γ * x) * z⁻¹ := by group
    _ = z * (z⁻¹ * γ * z) * z⁻¹ := by rw [hzx]
    _ = γ := by group

end Integral

end Langlands.TraceFormula
