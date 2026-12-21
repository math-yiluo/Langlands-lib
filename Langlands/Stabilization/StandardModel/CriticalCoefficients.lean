import Langlands.Stabilization.StandardModel.WeylWeights
import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.KerOne
import Langlands.Stabilization.Global.KappaOrders

/-! # Twisted coefficients in the critical cases -/

noncomputable section
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open Endoscopy.Tempered.MokComponents

universe u v

/-- Ambient split or quadratic twisted general linear group, in matrix
coordinates as in the two general linear cases of `Global.KappaOrdersStatement`. -/
def ClassicalGLTwist {W : Type u} [Group W] (L : TwistedMatrixLGroup W) : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ((∃ e : ComplexGL N ≃* L.dual, Continuous e ∧ Global.HasLifts L e (fun _ => id) ∧
      Global.HasTwist L e (UnitaryExtension.theta N)) ∨
    (∃ H : Subgroup W, H.index = 2 ∧
      ∃ e : (ComplexGL N × ComplexGL N) ≃* L.dual, Continuous e ∧
        Global.HasLifts L e (fun w x => if w ∈ H then x else x.swap) ∧
        Global.HasTwist L e (fun x => (UnitaryExtension.theta N x.2, UnitaryExtension.theta N x.1))))

/-- Centre and outer group hypotheses for a simple datum of twisted general
linear type. -/
structure SimpleTwist {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F]
    [NumberField F] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {D : EndoscopicDatum L a} (A : GlobalData F D) : Prop where
  ambient : ClassicalGLTwist L
  centre : fixedH D ≤ fixedG L
  cyclicG : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ A.G.ρ.ker)
  cyclicH : IsCyclic (Gal(AlgebraicClosure F/F) ⧸ A.H.ρ.ker)
  outer : Finite D.Out

/-- Arthur (4.3.5) on an untwisted classical group, for a parameter in its
image. `H` is the stabilizer of a lift in the outer group and `S` is the
component group after quotienting by the fixed dual centre. -/
def classicalConstant {O : Type*} [Group O] (H : Subgroup O) (S : Type*) : ℚ :=
  H.index * (Nat.card S : ℚ)⁻¹

/-- Arthur (3.2.6), (5.2.12)–(5.2.14) and Mok (6.2.2), (6.2.10).
The two doubled terms have opposite signs before transposition. -/
def CriticalCoefficientsStatement : Prop :=
  KerOneStatement → Global.KappaOrdersStatement.{u} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D), SimpleTwist A →
    (componentOrder (kappaG L) = 2 ∧ barredCentreOrder D = 1 ∧ k A = 1 ∧
      arthurCoefficient A = 1 / (2 * Nat.card D.Out)) ∧
    (∀ (H : Subgroup D.Out) (S : Type v),
      arthurCoefficient A * classicalConstant H S =
        1 / (2 * Nat.card H * Nat.card S)) ∧
    (∀ (H : Subgroup D.Out) (S : Type v) [Finite S] [Nonempty S]
        (q : ℕ) (x : Fin q → ℤˣ), (∀ i, x i = -1) →
      0 < arthurCoefficient A * classicalConstant H S * torusWeight x) ∧
    (arthurCoefficient A * classicalConstant (⊥ : Subgroup D.Out) (Case1 1 1) *
      torusWeight (fun _ : Fin 1 => -1) = 1 / 8) ∧
    (∀ a : ℤ, 0 < a →
      arthurCoefficient A * classicalConstant (⊥ : Subgroup D.Out) (Case2 1) *
        rankOneWeight a = -1 / 8) ∧
    (Subsingleton D.Out → arthurCoefficient A = 1 / 2 ∧
      ∀ (q r : ℕ) (h : q ≤ r) (x : Case1 q r),
        arthurCoefficient A * unitaryWeight h x =
          if x ∈ ell1 q r then 1 / 2 ^ (q + r - tIndex q r + 1) else 0)

end Langlands.Stabilization.StandardModel
