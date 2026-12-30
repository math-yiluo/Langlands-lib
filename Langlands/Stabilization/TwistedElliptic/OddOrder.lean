import Langlands.Stabilization.TwistedElliptic.ScalarConjugacy
import Langlands.Stabilization.TwistedElliptic.OrthogonalOrder
import Langlands.GroupScheme.OddOrthogonalMatrix.InnerAutomorphismEquiv
import Langlands.GroupScheme.Reductive.GeometricAdjoint

/-! # Odd orthogonal forms and the localization order in dimension at least five -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Quaternionic FirstKindInvolution ScalarNormOnePoints
open OddOrthogonalMatrix Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] {m : ℕ} {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

local instance oddNonempty : Nonempty (Fin (2 * m + 1)) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩

section Geometric

variable [CharZero F]

/-- Geometric realization of the scalar group of an odd-dimensional form. -/
def oddOrthogonalIso {q : (scalar F).QuadraticForms (Fin (2 * m + 1))}
    (hq : (scalar F).IsNondegenerateQuadratic q) :
    overClosure ((scalar F).normOneIsometryGroup q) ≅ groupScheme (Fin m) K := by
  let a : Index (Fin m) ≃ Fin (2 * m + 1) := Fintype.equivFinOfCardEq (by
    simp only [Index, Fintype.card_sum, Fintype.card_unique, Fintype.card_fin]
    omega)
  have hp : (scalar F).IsNondegenerateQuadratic (form (Fin m) F) := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    change Function.Injective ((scalar F).polar (form (Fin m) F)).vecMulLinear
    exact LinearMap.ker_eq_bot.mp (polarKernel_eq_bot two_ne_zero)
  have hr : (scalar F).IsNondegenerateQuadratic (reindexForm a (formMatrix (Fin m) F)) := by
    change IsUnit ((Matrix.reindexRingEquiv F a) ((scalar F).polar (form (Fin m) F)))
    exact IsUnit.map (Matrix.reindexRingEquiv F a) hp
  exact scalarNormOneGeometricIso hq hr ≪≫
    (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso
      (reindexGroupIso a (formMatrix (Fin m) F)).symm ≪≫
    baseChangeModelIso (toAlgebraicClosure F)

theorem reductive_oddSpecialOrthogonal {q : (scalar F).QuadraticForms (Fin (2 * m + 1))}
    (hq : (scalar F).IsNondegenerateQuadratic q) :
    IsConnectedReductive ((scalar F).normOneIsometryGroup q) :=
  IsConnectedReductive.of_fieldExtension («K» := K)
    ((isConnectedReductive_charZero (Fin m) K).of_iso (oddOrthogonalIso hq))

theorem reductive_specialOrthogonal {n : ℕ} [NeZero n]
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q) :
    IsConnectedReductive ((scalar F).normOneIsometryGroup q) := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * r ∨ n = 2 * r + 1 := ⟨n / 2, by omega⟩
  rcases hr with h | h <;> subst n
  · exact reductive_scalarEven_normOne q hq
  · exact reductive_oddSpecialOrthogonal hq

end Geometric

variable [NumberField F] (hG : IsConnectedReductive G)

/-- Any geometric form of the split odd model in rank at least two is
adjoint and satisfies both arithmetic conclusions. -/
theorem shaOrder_of_oddOrthogonalForm (hm : 2 ≤ m) (φ : overClosure G ≅ groupScheme (Fin m) K) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hm)
  have := hG.isAffineHom
  have ha : IsAdjoint G := IsAdjoint.of_fieldExtension («K» := K)
    ((TypeBNumbering.isAdjoint_groupScheme («K» := K) hm).of_iso φ)
  have h := hasse_of_adjoint ha
  exact ⟨(shaOrder_iff_hasse_of_trivial hG (trivial_of_oddOrthogonal hG φ)).mpr h, h⟩

theorem shaOrder_of_oddSpecialOrthogonal (hm : 2 ≤ m)
    {q : (scalar F).QuadraticForms (Fin (2 * m + 1))}
    (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG :=
  (shaOrder_of_oddOrthogonalForm hG hm
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso e ≪≫ oddOrthogonalIso hq)).1

/-- No Galois action or splitting hypotheses on the quadratic form. -/
theorem shaOrder_of_specialOrthogonal_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q)
    (e : G ≅ (scalar F).normOneIsometryGroup q) : HasShaOrder hG := by
  obtain ⟨r, hr⟩ : ∃ r, n = 2 * r ∨ n = 2 * r + 1 := ⟨n / 2, by omega⟩
  rcases hr with h | h <;> subst n
  · exact shaOrder_of_evenSpecialOrthogonal hG (by omega) hq e
  · exact shaOrder_of_oddSpecialOrthogonal hG (by omega) hq e

theorem shaOrder_specialOrthogonal_of_five_le {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {q : (scalar F).QuadraticForms (Fin n)} (hq : (scalar F).IsNondegenerateQuadratic q) :
    HasShaOrder (reductive_specialOrthogonal hq) :=
  shaOrder_of_specialOrthogonal_of_five_le _ hn hq (Iso.refl _)

end Langlands.Stabilization.TwistedElliptic
