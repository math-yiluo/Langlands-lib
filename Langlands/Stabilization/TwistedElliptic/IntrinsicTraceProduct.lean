import Langlands.Stabilization.TwistedElliptic.ConnectedTraceProduct

/-! # Trace products in the coordinates of the rational group -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TraceDensity

universe u

/-- The connected cohomological covolume is realized by a trace product on
    the entire adelic group, with parameter volumes common to a fixed
    geometric character module. -/
def IntrinsicTraceProductStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∃ vol : Place F → ℕ → ℝ → ℝ,
    ∀ {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A),
      SameCharacters G A → ∀ (v : ℝ), 0 < v → HasConnectedOrder hA v →
    ∀ (n : ℕ) (ρ : MatrixRepresentation A (Fin n)), IsClosedSubgroup ρ →
    ∃ da : AdelicMeasure A, IsCovolume da v ∧ IsTraceProduct ⊤ ρ vol da

/-- A trace product in intrinsic coordinates suffices for every closed inclusion. -/
def ConnectedTraceProductReductionStatement : Prop :=
  IntrinsicTraceProductStatement.{u} → ConnectedTraceProductStatement.{u}

end Langlands.Stabilization.TwistedElliptic
