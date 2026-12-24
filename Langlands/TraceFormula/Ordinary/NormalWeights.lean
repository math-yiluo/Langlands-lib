import Langlands.GroupScheme.Dynamic.NormalCocharacterWeights
import Langlands.GroupScheme.Dynamic.GeneralLinearCellBlock
import Langlands.GroupScheme.Dynamic.UnitaryLeviIntersection

/-! # The parabolic factor of a normal conjugate of a weight matrix -/

noncomputable section

open scoped Matrix InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme.GeneralLinear

variable {k : Type*} [RCLike k] {n : Type} [Fintype n] [DecidableEq n]

/-- Normality of the conjugate of the diagonal cocharacter at two. -/
def HasNormalWeights (e : n → ℤ) (g : GL n k) : Prop :=
  IsStarNormal ((g⁻¹ * diagonalUnits k e (positiveTwoUnit k) * g : GL n k).val)

/-- The weight value stays normal under every normalizer of a star-stable subgroup
of the block Levi containing that value. -/
theorem HasNormalWeights.of_normalizes {e : n → ℤ} {g : GL n k}
    (M : Subgroup (GL n k)) (hM : M ≤ blockLeviSubgroup k e)
    (hs : ∀ x ∈ M, star x ∈ M) (hD : diagonalUnits k e (positiveTwoUnit k) ∈ M)
    (hg : g ∈ Subgroup.normalizer M) : HasNormalWeights e g := by
  let D := diagonalUnits k e (positiveTwoUnit k)
  let B := g⁻¹ * D * g
  have hB : B ∈ M := by
    simpa only [inv_inv] using
      (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (M : Set (GL n k))).inv_mem hg) D).mp hD
  have hc := hM ((Subgroup.mem_normalizer_iff.mp hg (star B)).mp (hs B hB))
  have he (X : GL n k) (hx : X ∈ blockLeviSubgroup k e) : Commute X D := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, coe_diagonalUnits]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    by_cases h : e i = e j
    · rw [h]
    · rw [hx i j h, mul_zero, mul_zero]
  have hb : Commute (star B) B := by
    have h := (he _ hc).map (MulAut.conj g⁻¹).toMonoidHom
    change Commute (g⁻¹ * (g * star B * g⁻¹) * (g⁻¹)⁻¹) (g⁻¹ * D * (g⁻¹)⁻¹) at h
    rw [inv_inv, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right] at h
    exact h
  exact ⟨hb.map (Units.coeHom _)⟩

private theorem gram_blockLevi (e : n → ℤ) (X : GL n k)
    (h : IsStarNormal (X * diagonalUnits k e (positiveTwoUnit k) * X⁻¹ : GL n k).val) :
    star X * X ∈ blockLeviSubgroup k e := by
  let D := diagonalUnits k e (positiveTwoUnit k)
  let A := (X * D * X⁻¹).val
  let T : EuclideanSpace k n →L[k] EuclideanSpace k n := Matrix.toEuclideanCLM (n := n) (𝕜 := k) A
  let : IsStarNormal T := IsStarNormal.map (Matrix.toEuclideanCLM (n := n) (𝕜 := k)).toStarAlgHom A
  let v (i : n) := WithLp.toLp 2 (X.val.col i)
  have heig (i : n) : T (v i) = (2 : k) ^ e i • v i := by
    have hAX : A * X.val = X.val * D.val := by
      change (X * D * X⁻¹ : GL n k).val * X.val = _
      rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
    apply WithLp.ofLp_injective
    change A *ᵥ X.val.col i = (2 : k) ^ e i • X.val.col i
    rw [← Matrix.col_mul_eq_mulVec_col, hAX, coe_diagonalUnits]
    funext j
    simp only [Matrix.col_apply, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Units.val_zpow_eq_zpow_val]
    rfl
  intro i j hij
  have hne : (2 : k) ^ e i ≠ (2 : k) ^ e j := by
    intro he
    apply hij
    apply zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num)
    apply RCLike.ofReal_injective (K := k)
    simpa only [RCLike.ofReal_zpow, RCLike.ofReal_ofNat] using he
  have hz := Langlands.LinearAlgebra.inner_eq_zero_of_normal_eigenvectors T (heig i) (heig j) hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hz
  exact hz

/-- In an ordered parabolic-unitary factorization of `g`, normality at the single
separating weight value forces the parabolic factor to belong to the Levi. -/
theorem HasNormalWeights.mem_blockLevi {e : n → ℤ} {g p u : GL n k}
    (h : HasNormalWeights e g) (hp : p ∈ blockParabolicSubgroup k e)
    (hu : u.val ∈ Matrix.unitaryGroup n k) (hg : p * u = g) :
    p ∈ blockLeviSubgroup k e := by
  have hGram : g * star g ∈ blockLeviSubgroup k e := by
    have h' := gram_blockLevi e g⁻¹ (by rw [inv_inv]; exact h)
    simpa only [star_inv, mul_inv_rev, inv_inv] using (blockLeviSubgroup k e).inv_mem h'
  have hu' : u * star u = 1 := by
    apply Units.ext
    exact Matrix.mem_unitaryGroup_iff.mp hu
  rw [← hg, star_mul, ← mul_assoc, mul_assoc p u, hu', mul_one] at hGram
  have hp' : star p ∈ blockParabolicSubgroup k e := by
    exact ((blockParabolicSubgroup k e).mul_mem_cancel_left hp).mp
      (blockLeviSubgroup_le_blockParabolicSubgroup k e hGram)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (mem_blockParabolicSubgroup k e).mp hp i j hlt
  · have hz := (mem_blockParabolicSubgroup k e).mp hp' j i hgt
    simpa only [Units.coe_star, Matrix.star_apply, star_eq_zero] using hz

end Langlands.TraceFormula.Ordinary.Truncation
