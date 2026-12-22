import Langlands.Stabilization.StandardModel.FinitePlaceProduct

/-! # Separating an additional place in component distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Global Global.HeckeData

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- Two local linear forms and a joint form away from the indicated places.
Use extensions to all functions for evaluation on slices. -/
structure TwoPlaceForms (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (p : FinitePlace F) (q : Place F) where
  aux : (PlaceGroupPoints F G (.inr p) → ℂ) →ₗ[ℂ] ℂ
  here : (PlaceGroupPoints F G q → ℂ) →ₗ[ℂ] ℂ
  rest : (awayKernel F G {.inr p, q} → ℂ) →ₗ[ℂ] ℂ

namespace TwoPlaceForms

variable {p : FinitePlace F} {q : Place F} (A : TwoPlaceForms G p q)
    (D : HeckeData F G) (σ : Symmetries F G)

/-- Apply the local functional in one variable after substitution. -/
def contract {X Y Z : Type} (l : (X → ℂ) →ₗ[ℂ] ℂ) (i : X → Y → Z) :
    (Z → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f y := l fun x => f (i x y)
  map_add' f g := funext fun y => l.map_add (fun x => f (i x y)) (fun x => g (i x y))
  map_smul' c f := funext fun y => l.map_smul c (fun x => f (i x y))

def atAux : D.localTests σ (.inr p) →ₗ[ℂ] ℂ :=
  A.aux.comp (D.localTests σ (.inr p)).subtype

def atPlaceForm : D.localTests σ q →ₗ[ℂ] ℂ :=
  A.here.comp (D.localTests σ q).subtype

/-- Complement of the auxiliary finite place in the original product. -/
def awayAux : D.awayTests σ (.inr p) →ₗ[ℂ] ℂ :=
  A.rest.comp ((contract A.here fun y (z : awayKernel F G {.inr p, q}) =>
    awayPart (.inr p) (ofPlace F G q y * z.val)).comp (D.awayTests σ (.inr p)).subtype)

/-- Complement of the selected place in the second product. -/
def away : D.awayTests σ q →ₗ[ℂ] ℂ :=
  A.rest.comp ((contract A.aux fun x (z : awayKernel F G {.inr p, q}) =>
    awayPart q (ofPlace F G (.inr p) x * z.val)).comp (D.awayTests σ q).subtype)

end TwoPlaceForms

/-- The distribution obtained by extension at the auxiliary finite place
factors at any other split place, including an archimedean one. -/
def TwoPlaceProductStatement : Prop :=
  ∀ (hs : FinitePlaceProductStatement) {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G) (σ : Symmetries F G) (p : FinitePlace F) (q : Place F),
    (.inr p : Place F) ≠ q → ∀ (hp : D.Splits σ (.inr p)) (hq : D.Splits σ q)
      (A : TwoPlaceForms G p q) (f : D.localTests σ q) (g : D.awayTests σ q),
      ((hs D σ p hp).2 (A.atAux D σ) (A.awayAux D σ)).exists.choose
        (D.prodAt σ q hq f g) = A.atPlaceForm D σ f * A.away D σ g

end Langlands.Stabilization.StandardModel
