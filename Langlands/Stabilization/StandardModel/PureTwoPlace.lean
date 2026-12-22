import Langlands.Stabilization.StandardModel.PureComponentForms
import Langlands.Stabilization.StandardModel.TwoPlaceProduct

/-! # Keeping a selected archimedean factor in the simultaneous pure products -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered
open Coefficient Global Global.HeckeData ParameterImage

universe u v x c g m f h s a w y k r d b e

namespace PurePlaces

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {p : FinitePlace F} {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    {D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E}
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {index : J → ψ.Components} {U : PurePlaces D G p}
    {H : HeckeData F G} {σ : Symmetries F G}

/-- A pair of functionals on the group away from both the distinguished
finite place and the selected archimedean one. -/
abbrev Joint (U : PurePlaces D G p) (j : D.A) :=
  Pair ↥(awayKernel F G {Sum.inr p, U.loc (.inl (.inr j))})

variable (R : U.LocalForms ψ index) (j : D.A) (C : ψ.Components → U.Joint j)

/-- Retain the two given operator factors, using the joint complement. -/
def LocalForms.operatorForms (x : ψ.Components) : TwoPlaceForms G p (U.loc (.inl (.inr j))) where
  aux := (R.main x).op
  here := (R.rest x (.inl (.inr j))).op
  rest := (C x).op

/-- Retain the two given transfer factors, using the joint complement. -/
def LocalForms.endoscopicForms (x : ψ.Components) : TwoPlaceForms G p (U.loc (.inl (.inr j))) where
  aux := (R.main x).endo
  here := (R.rest x (.inl (.inr j))).endo
  rest := (C x).endo

/-- Compatibility with both successive evaluations at the two places. -/
def LocalForms.Separated (X : ComponentForms ψ H σ p) : Prop :=
  ∀ x, X.opHere x = (R.operatorForms j C x).atAux H σ ∧
    X.opAway x = (R.operatorForms j C x).awayAux H σ ∧
    X.endoHere x = (R.endoscopicForms j C x).atAux H σ ∧
    X.endoAway x = (R.endoscopicForms j C x).awayAux H σ

end PurePlaces

/-- Construct the two global distributions for simultaneous tests with
an independently accessible factor at one archimedean place. -/
def PureTwoPlaceStatement : Prop :=
  PureComponentFormsStatement.{u,v,x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} →
  RestrictedProductFormsStatement.{max s a w,0,0,max x f h s a w y k r d b e} →
  ComponentFormsStatement.{u,v,0} → ParameterImageStatement.{u,v,0} →
  ComponentSignsStatement.{u,v,0} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) (_ : ψ.FiniteAbelian)
    (B : Barred ψ.centralizer (fixedG L.untwisted)) (A : ψ.AdjointBasis)
    {F : Type} [Field F] [NumberField F] (roots : RootNumbers A F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {H : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
    (hsplit : H.Splits σ (.inr p))
    {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    (D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E) (_ : D.Inputs)
    (U : PurePlaces D G p) (ht : U.Admissible H σ)
    (index : J → ψ.Components) (R : U.LocalForms ψ index) (j : D.A),
    U.Evaluates ht hsplit ∧ ∃ (X : ComponentForms ψ H σ p) (C : ψ.Components → U.Joint j),
      X.barred = B ∧ X.adjoint = A ∧ HEq X.roots roots ∧ X.Identities hs ha ∧
      R.Separated j C X ∧ R.Products ht X ∧ D.PureTerms (X.terms hs ha) index (U.test ht hsplit)

end Langlands.Stabilization.StandardModel
