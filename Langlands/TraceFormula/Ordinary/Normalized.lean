import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice

/-! # Ordinary specialization of the normalized discrete datum -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
  Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

universe u

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A)

local notation "H" => AdelicGroupPoints F G

/-- The full real character dual in coordinates `e`, with the identity twist,
trivial auxiliary characters and the ordinary right action on the canonical quotient. -/
def ordinaryDatum : Datum hG A where
  θ := MulEquiv.refl _
  ω := 1
  a := 1
  ξ := 1
  continuous_ξ := continuous_const
  normOne _ _ := rfl
  fixed _ _ _ := rfl
  transform _ _ := (one_mul 1).symm
  θa := 1
  log_θ _ := rfl
  periodic := ⟨1, Nat.one_pos, pow_one _⟩
  project := e.toContinuousLinearMap
  embed := e.symm.toLinearEquiv.toLinearMap
  project_embed := e.apply_symm_apply
  project_θ _ := rfl
  range_embed := by
    rw [LinearMap.range_eq_top.mpr e.symm.surjective, sub_self, LinearMap.ker_zero]
  U := LinearIsometryEquiv.refl ℂ _
  covariance := by
    intro g x
    simp [adjoint_apply]

namespace ordinaryDatum

@[simp] theorem height (g : H) : (ordinaryDatum hG e).height g = e (characterLog F G g) := by
  rw [Datum.height]
  change e (characterLog F G 1 + characterLog F G g) = _
  rw [characterLog_one, zero_add]

theorem height_eq_zero_iff (g : H) :
    (ordinaryDatum hG e).height g = 0 ↔ g ∈ normOneSubgroup F G := by
  rw [height, map_eq_zero_iff _ e.injective, characterLog_eq_zero_iff]

theorem ker_split : (ordinaryDatum hG e).split.h.toMonoidHom.ker = normOneSubgroup F G := by
  ext g
  change e (characterLog F G g) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective, characterLog_eq_zero_iff]

@[simp] theorem determinant : centralDeterminant (ordinaryDatum hG e).θa = 1 :=
  centralDeterminant_one

theorem action : (ordinaryDatum hG e).action =
    canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG := by
  ext g x
  rw [Datum.action, characterTwist_apply]
  rw [show (ordinaryDatum hG e).ξ g = 1 from rfl, Circle.coe_one, one_smul]

theorem test_apply (f : H → ℂ) (p : A) (g : H) :
    (ordinaryDatum hG e).test f p g = (𝐞 (-⟪e (characterLog F G g), p⟫) : ℂ) * f g := by
  rw [Datum.test_apply, height, determinant]
  simp

@[simp] theorem test_zero (f : H → ℂ) : (ordinaryDatum hG e).test f 0 = f := by
  funext g
  simp [test_apply]

theorem splitTest_apply (f : H → ℂ) (g : H) (x : A) :
    (ordinaryDatum hG e).splitTest f (g, x) = f (g * (ordinaryDatum hG e).lift x) := by
  simp [Datum.splitTest]

@[simp] theorem splitTest_zero (f : H → ℂ) (g : H) :
    (ordinaryDatum hG e).splitTest f (g, 0) = f g := by
  simp [splitTest_apply]

end ordinaryDatum

end Langlands.TraceFormula.Ordinary
