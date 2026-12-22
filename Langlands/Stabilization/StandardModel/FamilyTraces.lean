import Langlands.Stabilization.StandardModel.ComponentForms
import Langlands.Stabilization.Global.HeckeWeights
import Langlands.Endoscopy.Tempered.MokSummedStatement

/-! # The spectral side of the critical identities on compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r

namespace FamilyTraces

variable {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D) (U : Finset J.simple)

/-- A finite set of simple data that contains every nonempty fibre at the label. -/
def Covers : Prop := ∀ e : J.simple, e ∉ U → J.fibre t c e = ∅

/-- Assign each isotypic summand to its own simple datum. -/
def part (hU : Covers J t c U) (l : J.Index t c) : ↥U :=
  ⟨l.1, Classical.byContradiction fun h =>
    (Set.nonempty_of_mem (s := J.fibre t c l.1) l.2.property).ne_empty (hU l.1 h)⟩

/-- The unweighted discrete trace on the actual representative at a simple datum. -/
def trace (g : J.simple) (Y : J.system.Fam) : ℂ :=
  operatorTrace ((J.stage g).D.operator (B.M g.val).T.transfer.val t c
    (B.representatives J.datum J.ell J.σ Y g.val))

variable (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (e : E) (he : Function.Surjective (J.system.member e))
    (X : ComponentForms ψ (B.Y e).D (J.σ e) p)

/-- Compatible families with one spectral piece per retained simple datum.
The weights are those of the Hecke comparison. -/
def families : MokSummed.GlobalFamilies.{0,0,i,i} (X.terms hs ha) where
  Fam := J.system.Fam
  member := J.system.member e
  embeds := he
  Gs := ↥U
  iota g := B.iota g.val.val
  trR g := trace J t c g.val

/-- Preserve the individual multiplicity spaces and irreducible representations
of the discrete trace expansion when grouping its terms into pieces. -/
def expansion (hU : Covers J t c U) (π : J.Models t c) :
    J.system.Expansion.{w,i,0,0,0,i,i,i,0} (families J t c U hs ha e he X).spectral where
  families := Equiv.refl _
  coord g := g.val.val
  volume := J.volume
  I := J.Index t c
  part := part J t c U hU
  rep := (J.expansion t c π).rep
  irreducible := (J.expansion t c π).irreducible
  c := (J.expansion t c π).c
  nonneg := (J.expansion t c π).nonneg

end FamilyTraces

open FamilyTraces

/-- Identify the finite weighted sum with the full simple trace sum, and
construct the presentation by nonnegative irreducible characters. -/
def FamilyTracesStatement : Prop :=
  HeckeFamilyStatement.{w,i,0,0,0,i,i} → HeckeLevelsStatement →
  FamilyProjectionStatement.{w,i,0,0,0,i,i} → HeckeWeightsStatement.{u,i,w} →
  HeckeMultiplicityStatement.{0} → LeadingOrbitSumsStatement.{i,i,0,0,0} →
  HeckePositiveStatement.{w,i,0,i,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D) (U : Finset J.simple)
    (hU : Covers J t c U), B.Admissible → B.SymmetricTransfer J.σ →
    J.Traceable t c → J.Bounded t c →
    (∀ e : E, J.system.Lifts e → Function.Surjective (J.system.member e)) ∧
    Nonempty (J.Models t c) ∧
    ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
      {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
      {ψ : ParameterImage M R} {p : FinitePlace F}
      (e : E) (he : Function.Surjective (J.system.member e))
      (X : ComponentForms ψ (B.Y e).D (J.σ e) p) (π : J.Models t c),
      let Q := families J t c U hs ha e he X
      let H := expansion J t c U hs ha e he X hU π
      Q.spectral.Embeds ∧ H.Presents ∧ H.Bounded ∧
      (∀ g Y, Q.spectral.piece g Y = J.traced t c g.val.val Y) ∧
      (∀ Y, Q.spectral.lhs Y = ∑' g, J.traced t c g Y) ∧
      (J.FiniteMultiplicity t c → ∀ l, 0 < H.c l)

end Langlands.Stabilization.StandardModel
