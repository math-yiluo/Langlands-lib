import Langlands.Stabilization.StandardModel.ComponentForms
import Langlands.Stabilization.StandardModel.RestrictedProductForms
import Langlands.Endoscopy.Tempered.PureLocalizationStatement

/-! # From local traces and transfers to the two ordered component products -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered
open Coefficient Global Global.HeckeData ParameterImage

universe u v x c g m f h s a w y k r d b e

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {p : FinitePlace F} {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    (D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E)

/-- An enumeration of the places away from `p` and identifications of all
source groups with the actual local groups. -/
structure PurePlaces (G : GroupScheme (Spec (CommRingCat.of F))) (p : FinitePlace F) where
  loc : (D.S ⊕ D.A) ⊕ D.W → Place F
  inj : Function.Injective loc
  away : ∀ j, loc j ≠ Sum.inr p
  covers : ∀ v, v ≠ Sum.inr p → ∃ j, loc j = v
  auxFinite : ∀ j, ∃ v, loc (.inl (.inl j)) = Sum.inr v
  archInfinite : ∀ j, ∃ v, loc (.inl (.inr j)) = Sum.inl v
  awayFinite : ∀ j, ∃ v, loc (.inr j) = Sum.inr v
  here : PlaceGroupPoints F G (.inr p) ≃ₜ* D.distinguished.space.G
  aux : ∀ j, PlaceGroupPoints F G (loc (.inl (.inl j))) ≃ₜ* (D.aux j).space.G
  arch : ∀ j, PlaceGroupPoints F G (loc (.inl (.inr j))) ≃ₜ* (D.arch j).space.G
  other : ∀ j, PlaceGroupPoints F G (loc (.inr j)) ≃ₜ* (D.away j).space.G

namespace PurePlaces

variable {D} (U : PurePlaces D G p)

/-- All places of the complementary product which need to be retained. -/
def window (z : D.Test) : Finset ((D.S ⊕ D.A) ⊕ D.W) :=
  (Finset.univ.disjSum Finset.univ).disjSum z.extra

/-- Local functions on the complementary groups, in the order of the family. -/
def factor (t : D.Source) : ∀ j, PlaceGroupPoints F G (U.loc j) → ℂ
  | .inl (.inl j) => (D.aux j).space.eval (t.p j) ∘ U.aux j
  | .inl (.inr j) => (D.arch j).space.eval (t.t j) ∘ U.arch j
  | .inr j => (D.away j).space.eval (t.away j) ∘ U.other j

abbrev Away := ↥(awayKernel F G {Sum.inr p})

/-- The complementary source test is independent of the choice of transfers. -/
def complementary (t : D.Source) (a : Away (G := G) (p := p)) : ℂ :=
  ∏ᶠ j, U.factor t j (atPlace F G (U.loc j) a.val)

/-- Restrictedness and membership in the actual Hecke slice spaces. -/
structure Admissible (H : HeckeData F G) (σ : Symmetries F G) : Prop where
  here_mem : ∀ l, D.distinguished.space.eval l ∘ U.here ∈ H.localTests σ (.inr p)
  restricted : ∀ (z : D.Test) (a : Away (G := G) (p := p)),
    Function.HasFiniteMulSupport (fun j => U.factor z.src j (atPlace F G (U.loc j) a.val))
  rest_mem : ∀ z : D.Test, U.complementary z.src ∈ H.awayTests σ (.inr p)

variable {H : HeckeData F G} {σ : Symmetries F G}

/-- The test inserted into the global component distributions. -/
def test (ht : U.Admissible H σ) (hsplit : H.Splits σ (.inr p)) (z : D.Test) : H.symmetric σ :=
  H.prodAt σ (.inr p) hsplit ⟨_, ht.here_mem z.src.f⟩ ⟨_, ht.rest_mem z⟩

/-- At each adelic point the test is the indicated finite product once the
set of coordinates contains a sufficiently large finite set. -/
def Evaluates (ht : U.Admissible H σ) (hsplit : H.Splits σ (.inr p)) : Prop :=
  ∀ (z : D.Test) (a : AdelicGroupPoints F G), ∃ t, window z ⊆ t ∧
    ∀ s : Finset ((D.S ⊕ D.A) ⊕ D.W), t ⊆ s →
      (U.test ht hsplit z).val a =
        D.distinguished.space.eval z.src.f (U.here (atPlace F G (.inr p) a)) *
        ∏ j ∈ s, U.factor z.src j (atPlace F G (U.loc j) a)

/-- A pair of linear functionals on the source. The second is evaluated on
the source by transfer, without choosing a distinguished matching function. -/
structure Pair (V : Type) where
  op : (V → ℂ) →ₗ[ℂ] ℂ
  endo : (V → ℂ) →ₗ[ℂ] ℂ

def Pair.Realizes {V : Type} [Group V] [TopologicalSpace V]
    {Q : Type*} (R : Pair V) (B : Simultaneous.Place N Q) (l : V ≃ₜ* B.space.G) (i : J) : Prop :=
  (∀ f, R.op (B.space.eval f ∘ l) = (B.pair i).op f) ∧
  ∀ f t, (B.target i).Matches f t → R.endo (B.space.eval f ∘ l) = (B.pair i).stable t

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P}

/-- Linear realizations indexed by the full component group. The index map
selects the components seen by the simultaneous family. -/
structure LocalForms (ψ : ParameterImage L P) (index : J → ψ.Components) where
  main : ψ.Components → Pair (PlaceGroupPoints F G (.inr p))
  rest : ψ.Components → ∀ j, Pair (PlaceGroupPoints F G (U.loc j))
  distinguished : ∀ i, (main (index i)).Realizes D.distinguished U.here i
  auxiliary : ∀ i j, (rest (index i) (.inl (.inl j))).Realizes (D.aux j) (U.aux j) i
  infinite : ∀ i j, (rest (index i) (.inl (.inr j))).Realizes (D.arch j) (U.arch j) i
  remaining : ∀ i j, (rest (index i) (.inr j)).Realizes (D.away j) (U.other j) i
  omitted : ∀ x, x ∉ Set.range index → ∀ j,
    let b := (D.away j).space.eval (D.basic j) ∘ U.other j
    (rest x (.inr j)).op b = 1 ∧ (rest x (.inr j)).endo b = 1

variable {U} {index : J → ψ.Components} (R : U.LocalForms ψ index)

/-- Prescribe the actual four factors, including the complementary products
for components outside the summation set. -/
def LocalForms.Products (ht : U.Admissible H σ) (X : ComponentForms ψ H σ p) : Prop :=
  (∀ x f, X.opHere x f = (R.main x).op f.val ∧ X.endoHere x f = (R.main x).endo f.val) ∧
  ∀ x (z : D.Test),
    X.opAway x ⟨_, ht.rest_mem z⟩ = ∏ j ∈ window z, (R.rest x j).op (U.factor z.src j) ∧
    X.endoAway x ⟨_, ht.rest_mem z⟩ = ∏ j ∈ window z, (R.rest x j).endo (U.factor z.src j)

end PurePlaces

/-- Construct both linear forms from local distributions, retaining the
geometric data and the common source of the two ordered products. -/
def PureComponentFormsStatement : Prop :=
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
    (index : J → ψ.Components) (R : U.LocalForms ψ index),
    U.Evaluates ht hsplit ∧ ∃ X : ComponentForms ψ H σ p,
      X.barred = B ∧ X.adjoint = A ∧ HEq X.roots roots ∧ X.Identities hs ha ∧
      R.Products ht X ∧ D.PureTerms (X.terms hs ha) index (U.test ht hsplit)

end Langlands.Stabilization.StandardModel
