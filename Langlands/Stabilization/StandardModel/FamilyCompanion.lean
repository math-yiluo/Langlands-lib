import Langlands.Stabilization.StandardModel.CompanionTrace
import Langlands.Endoscopy.Tempered.MokSummedStatement

/-! # Adding the companion trace to the compatible-family spectral side -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i r m j k z b

namespace FamilyCompanion

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,j,k,z} A Q.spectral) (e : A.E)
    (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))

/-- The projection to the companion member of the same compatible family. -/
def member (Y : Q.Fam) : A.Test e := A.member e (E.families Y)

/-- Uniform admissibility of the induction on each Hecke bound. -/
def FiniteRange : Prop := ∀ d : (A.H e).Bound,
  ∃ S : Submodule ℂ T.induction.V, FiniteDimensional ℂ S ∧
    ∀ f : A.Test e, (A.H e).HasBound d f.val → ∀ x, T.induction.act f x ∈ S

variable {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (A.H e) (A.σ e) p)
    (x : ψ.Components)

/-- The new piece in the doubled identity. -/
def extra (Y : Q.Fam) : ℂ :=
  (1 / 8 : ℂ) * (T.levi (member E e Y) - X.op hs x (member E e Y))

/-- Realize the added characters by the compressed operators on the irreducible
summands of the negative space. -/
structure Models (B : T.Decomposition.{z,b}) where
  rep : B.I → TestAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e))
  irreducible : ∀ l, IsTopologicallyIrreducible (rep l).π
  trace : ∀ l f, operatorTrace ((rep l).act f) = operatorTrace (E := ↥(B.W l))
    (orthogonalCompression (B.W l) (orthogonalCompression T.negative (T.induction.act f)))

/-- Use a separate piece for the companion even if its coordinate occurs
among the ordinary simple data. -/
def expansion (B : T.Decomposition.{z,b}) (π : Models E e T B) :
    A.Expansion.{w,i,r,0,0,m,j,max k b,z} (Q.spectralWith (extra E e T hs X x)) where
  families := E.families
  coord := fun g => g.elim e E.coord
  volume := E.volume
  I := E.I ⊕ B.I
  part := Sum.elim (fun l => some (E.part l)) (fun _ => none)
  rep := fun l => match l with
    | .inl l => E.rep l
    | .inr l => π.rep l
  irreducible := fun l => match l with
    | .inl l => E.irreducible l
    | .inr l => π.irreducible l
  c := Sum.elim E.c (fun _ => 1 / 4)
  nonneg := fun l => match l with
    | .inl l => E.nonneg l
    | .inr _ => by change (0 : ℝ) ≤ 1 / 4; norm_num

end FamilyCompanion

open FamilyCompanion

/-- Extend a bounded presentation by the companion piece, retaining the
surjective projection and giving its contribution to the total sum. -/
def FamilyCompanionStatement : Prop :=
  CompanionTraceStatement.{u,v,z,b} → HilbertSumTraceStatement.{z,b} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,j,k,z} A Q.spectral) (e : A.E)
    (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (A.H e) (A.σ e) p)
    (x : ψ.Components) (B : T.Decomposition.{z,b}),
    E.Presents → E.Bounded → Function.Surjective (A.member e) → FiniteRange E e T →
    (∀ f g, T.levi ((A.H e).prodAt (A.σ e) (.inr p) X.split f g) = X.endoHere x f * X.endoAway x g) →
    (∀ f g, T.twisted ((A.H e).prodAt (A.σ e) (.inr p) X.split f g) = X.opHere x f * X.opAway x g) →
    let L' := Q.spectralWith (extra E e T hs X x)
    Function.Surjective (member E e) ∧ L'.Embeds ∧
    (∀ f, X.endo hs x f = T.levi f ∧ X.op hs x f = T.twisted f) ∧
    (∀ Y, L'.piece none Y = (1 / 4 : ℂ) * T.negativeTrace (member E e Y) ∧
      L'.lhs Y = Q.spectral.lhs Y + extra E e T hs X x Y) ∧
    ∃ π : Models E e T B, let H := expansion E e T hs X x B π
      H.Presents ∧ H.Bounded

end Langlands.Stabilization.StandardModel
