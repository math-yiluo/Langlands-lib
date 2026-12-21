import Langlands.Stabilization.Global.PlaceTests

/-! # Separating a finite place in the global Hecke module -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Global Global.HeckeData

/-- Products span at a finite place. Consequently a local and a complementary
linear form determine one global linear form on the actual symmetric tests. -/
def FinitePlaceProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G) (p : FinitePlace F)
    (h : D.Splits σ (.inr p)),
    Submodule.span ℂ (Set.range (fun x : D.localTests σ (.inr p) × D.awayTests σ (.inr p) =>
      D.prodAt σ (.inr p) h x.1 x.2)) = ⊤ ∧
    ∀ (l : D.localTests σ (.inr p) →ₗ[ℂ] ℂ) (r : D.awayTests σ (.inr p) →ₗ[ℂ] ℂ),
      ∃! A : D.symmetric σ →ₗ[ℂ] ℂ, ∀ f g, A (D.prodAt σ (.inr p) h f g) = l f * r g

end Langlands.Stabilization.StandardModel
