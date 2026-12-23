import Langlands.Stabilization.StandardModel.ExceptionalLevi
import Langlands.Stabilization.StandardModel.FamilyCompanion

/-! # A positive character expansion for the exceptional families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i r m k z b y

open ExceptionalLevi ExceptionalFamilies FamilyCompanion

namespace ExceptionalExpansion

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,m} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,m,k,z} A Q.spectral) (e : A.E)
    (P : ExceptionalLevi.Packet.{y} C)
    (T : P.I → CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))

/-- On each Hecke bound, only finitely many packet members contribute. -/
def Active : Prop := ∀ d : (A.H e).Bound, ∃ U : Finset P.I,
  ∀ f : A.Test e, (A.H e).HasBound d f.val → ∀ i ∉ U, (T i).induction.act f = 0

variable (B : ∀ i, (T i).Decomposition.{z,b}) (c : ℚ)
    (hn : ∀ i, 0 ≤ scale P c i) (π : ∀ i, Models E e (T i) (B i))

/-- Add one piece indexed internally by packet members and occurrences in
their negative eigenspaces, preserving the ordinary pieces. -/
def expansion : A.Expansion.{w,i,r,0,0,m,m,max k y b,z} (Q.spectralWith (correction Q c)) where
  families := E.families
  coord := fun g => g.elim e E.coord
  volume := E.volume
  I := E.I ⊕ (Σ i, (B i).I)
  part := Sum.elim (fun l => some (E.part l)) (fun _ => none)
  rep := fun l => match l with
    | .inl l => E.rep l
    | .inr l => (π l.1).rep l.2
  irreducible := fun l => match l with
    | .inl l => E.irreducible l
    | .inr l => (π l.1).irreducible l.2
  c := Sum.elim E.c (fun l => scale P c l.1 * (1 / 4))
  nonneg := fun l => match l with
    | .inl l => E.nonneg l
    | .inr l => mul_nonneg (hn l.1) (by norm_num : (0 : ℝ) ≤ 1 / 4)

end ExceptionalExpansion

open ExceptionalExpansion

/-- Construct the positive expansion of the additional term together with
the discrete traces of the same compatible families. -/
def ExceptionalExpansionStatement : Prop :=
  ExceptionalLeviStatement.{m,y,z} → CompanionTraceStatement.{u,v,z,b} →
  HilbertSumTraceStatement.{z,b} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,m} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,m,k,z} A Q.spectral) (e : A.E)
    (P : ExceptionalLevi.Packet.{y} C)
    (T : P.I → CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    (B : ∀ i, (T i).Decomposition.{z,b}) (c : ℚ),
    0 < c → E.Presents → E.Bounded → ExceptionalLevi.Expansions P Q T (member E e) →
    Active E e P T → (∀ i, FiniteRange E e (T i)) →
    ∃ (hn : ∀ i, 0 ≤ scale P c i) (π : ∀ i, Models E e (T i) (B i)),
      let H := ExceptionalExpansion.expansion E e P T B c hn π
      H.Presents ∧ H.Bounded ∧ ∀ Y, (Function.support fun l => H.term l Y).Finite

end Langlands.Stabilization.StandardModel
