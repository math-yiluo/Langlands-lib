import Langlands.Weil.RealAbelianizationStatement

/-! # The signed norm realizes the abelianization of the real Weil group -/

namespace Langlands.Weil.Archimedean.RealWeil

universe u
open scoped commutatorElement

/-- Clearing the denominator in `z = y / star y` gives an equation linear in `y`
over the reals. The solution `1 + z` vanishes only at `-1`, where `i` works. -/
private theorem exists_mul_star_eq (z : ℂˣ) (hz : complexNorm z = 1) :
    ∃ y : ℂˣ, z * star y = y := by
  by_cases h : (z : ℂ) = -1
  · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, Units.ext ?_⟩
    change (z : ℂ) * star Complex.I = Complex.I
    rw [h, Complex.star_def, Complex.conj_I, neg_one_mul, neg_neg]
  · have hn : Complex.normSq (z : ℂ) = 1 := congrArg Units.val hz
    have hne : 1 + (z : ℂ) ≠ 0 := fun he => h (eq_neg_of_add_eq_zero_right he)
    refine ⟨Units.mk0 (1 + (z : ℂ)) hne, Units.ext ?_⟩
    change (z : ℂ) * star (1 + (z : ℂ)) = 1 + (z : ℂ)
    rw [Complex.star_def, map_add, map_one, mul_add, mul_one, Complex.mul_conj, hn,
      Complex.ofReal_one, add_comm]

/-- Every element of the signed norm kernel is a single commutator with `j`. -/
theorem exists_commutator_j (w : RealWeil) (hw : abelianCoordinate w = 1) :
    ∃ y : ℂˣ, w = ⁅ofComplex y, j⁆ := by
  rcases w with ⟨z, _ | _⟩
  · change abelianCoordinate (ofComplex z) = 1 at hw
    rw [abelianCoordinate_ofComplex] at hw
    obtain ⟨y, hy⟩ := exists_mul_star_eq z hw
    refine ⟨y, ?_⟩
    change ofComplex z = ⁅ofComplex y, j⁆
    rw [commutatorElement_def, mul_assoc (ofComplex y) j, mul_assoc (ofComplex y),
      ← map_inv, j_conjugation, star_inv, ← map_mul, ← eq_mul_inv_iff_mul_eq.mpr hy]
  · have hn := congrArg Units.val hw
    change (-1 : ℝ) * (complexNorm z : ℝ) = 1 at hn
    linarith [complexNorm_pos z]

/-- The kernel of the signed norm is the commutator subgroup, and the signed norm
has the universal property of the abelianization. -/
theorem abelianization : AbelianizationStatement.{u} := by
  have hker : abelianCoordinate.toMonoidHom.ker = commutator RealWeil := by
    refine le_antisymm ?_ (Abelianization.commutator_subset_ker _)
    intro w hw
    obtain ⟨y, rfl⟩ := exists_commutator_j w hw
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure ⟨ofComplex y, j, rfl⟩
  refine ⟨hker, exists_commutator_j, ?_⟩
  intro A _ χ
  have hχ : abelianCoordinate.toMonoidHom.ker ≤ χ.ker :=
    hker.le.trans (Abelianization.commutator_subset_ker χ)
  let q := abelianCoordinate.toMonoidHom
  have hs : Function.RightInverse abelianSection q := abelianCoordinate_section
  refine ⟨q.liftOfRightInverse abelianSection hs ⟨χ, hχ⟩, ?_, ?_⟩
  · exact fun w => (q.liftOfRightInverse_comp_apply abelianSection hs ⟨χ, hχ⟩ w).symm
  · intro ξ hξ
    exact q.eq_liftOfRightInverse abelianSection hs χ hχ ξ (MonoidHom.ext fun w => (hξ w).symm)

end Langlands.Weil.Archimedean.RealWeil
