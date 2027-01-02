import Langlands.Global.SmoothWhittakerExpansion.Torus

/-! # The pinned general linear twist and the automorphic Whittaker functional -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RankinSelbergGlobal
  Langlands.Global.RankinSelbergGlobal.Unfolding Langlands.Global.SmoothWhittakerExpansion

namespace Langlands.Stabilization.StandardModel
universe u
namespace WhittakerTwist

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

/-- The diagonal with successive ratios minus one and final entry one. -/
def alternating : Points F (r + 1) :=
  torusPoint (m := fun _ : Fin r => (-1 : F)) (fun _ => neg_ne_zero.mpr one_ne_zero)

/-- The signed inverse transpose with the order of the coordinates reversed. -/
def theta : Points F (r + 1) ≃* Points F (r + 1) :=
  (dualConj F (r + 1)).trans (MulAut.conj (alternating F r))

/-- Restriction of the twist to the standard upper unitriangular group. -/
def onN : unipotentAdelic F (r + 1) ≃ₜ* unipotentAdelic F (r + 1) :=
  (dualConjUnipotentContinuous F (r + 1)).trans
    (torusConj (m := fun _ : Fin r => (-1 : F)) (fun _ => neg_ne_zero.mpr one_ne_zero))

/-- Left invariance under the rational points. -/
def Rational (f : Points F (r + 1) → ℂ) : Prop :=
  ∀ k ∈ AdelicGroupPoints.rationalSubgroup F (Scheme F (r + 1)), ∀ x, f (k * x) = f x

end WhittakerTwist
open WhittakerTwist

def WhittakerTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (r : ℕ) (ψ : AddChar (Adeles F) ℂ),
    (∀ x : F, ψ (algebraMap F (Adeles F) x) = 1) →
    (∀ n : unipotentAdelic F (r + 1), (onN F r n : Points F (r + 1)) = theta F r n ∧
      genericCharacter F r ψ (fun _ => 1) (onN F r n) = genericCharacter F r ψ (fun _ => 1) n) ∧
    ∀ f : Points F (r + 1) → ℂ, Rational F r f → ∀ g,
      whittaker F r ψ (f ∘ theta F r) g = whittaker F r ψ f (theta F r g)

end Langlands.Stabilization.StandardModel
