import Langlands.Stabilization.StandardModel.ComponentForms
import Langlands.Stabilization.Global.SupplementaryTraces
import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Analysis.HilbertSumTraceStatement

/-! # The companion contribution as a sum of characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Global Global.HeckeData

universe u v z k

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)}

/-- The induced action at the companion Levi and the normalized self-intertwiner
attached to the regular Weyl involution. -/
structure CompanionAction (M : HaarData H) (Q : Submodule ℂ (H → ℂ)) where
  induction : TestAction.{z} M Q
  R : induction.V →L[ℂ] induction.V
  involution : ∀ v, R (R v) = v
  commutes : ∀ h, Commute R (induction.π h)

namespace CompanionAction

variable (T : CompanionAction.{z} M Q)

/-- The Siegel Levi character on the induced action. -/
def levi (f : Q) : ℂ := operatorTrace (T.induction.act f)

/-- The trace with the regular normalized intertwiner. -/
def twisted (f : Q) : ℂ := operatorTrace (T.R ∘L T.induction.act f)

/-- The minus eigenspace of the normalized intertwiner. -/
def negative : Submodule ℂ T.induction.V := (T.R + 1).ker

instance negativeComplete : CompleteSpace T.negative :=
  (T.R + 1).isClosed_ker.completeSpace_coe

/-- Trace of the induced operator on the negative eigenspace. -/
def negativeTrace (f : Q) : ℂ :=
  operatorTrace (orthogonalCompression T.negative (T.induction.act f))

/-- An irreducible Hilbert sum decomposition of the negative eigenspace,
indexed by occurrences, with the actions of the original group on the summands. -/
structure Decomposition where
  I : Type k
  W : I → Submodule ℂ T.negative
  [complete : ∀ i, CompleteSpace (W i)]
  sum : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ)
  π : ∀ i, H →* ((W i) →L[ℂ] (W i))
  intertwines : ∀ i h (w : W i), (π i h w).val.val = T.induction.π h w.val.val
  irreducible : ∀ i, IsTopologicallyIrreducible (π i)

attribute [instance] Decomposition.complete

/-- Character expansion of the difference, with the induced test operators
compressed to the given summands. -/
def Characters (D : T.Decomposition.{_,k}) : Prop :=
  ∃ rep : D.I → TestAction.{z} M Q,
    (∀ i, IsTopologicallyIrreducible (rep i).π) ∧
    ∀ f : Q,
      (∀ i, operatorTrace ((rep i).act f) = operatorTrace (E := ↥(D.W i))
        (orthogonalCompression (D.W i) (orthogonalCompression T.negative (T.induction.act f)))) ∧
      Summable (fun i => ‖operatorTrace ((rep i).act f)‖) ∧
      HasSum (fun i => (1 / 4 : ℂ) * operatorTrace ((rep i).act f))
        ((1 / 8 : ℂ) * (T.levi f - T.twisted f))

/-- The trace in the companion term and its negative-space version. -/
def Formula : Prop :=
  ∀ f : Q,
    IsTraceClass (T.R ∘L T.induction.act f) ∧
    IsTraceClass ((1 - T.R) ∘L T.induction.act f) ∧
    (1 / 8 : ℂ) * (T.levi f - T.twisted f) =
      (1 / 8 : ℂ) * operatorTrace ((1 - T.R) ∘L T.induction.act f) ∧
    (1 / 8 : ℂ) * operatorTrace ((1 - T.R) ∘L T.induction.act f) =
      (1 / 4 : ℂ) * operatorTrace (orthogonalCompression T.negative (T.induction.act f))

end CompanionAction

/-- Identification of both traces on the full module by their local and
complementary products. -/
def CompanionAction.ComponentIdentification : Prop :=
  ∀ (hs : FinitePlaceProductStatement)
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}
    (X : ComponentForms ψ D σ p) (x : ψ.Components)
    {M : HaarData (AdelicGroupPoints F G)} (T : CompanionAction.{z} M (D.symmetric σ)),
    (∀ f g, T.levi (D.prodAt σ (.inr p) X.split f g) = X.endoHere x f * X.endoAway x g) →
    (∀ f g, T.twisted (D.prodAt σ (.inr p) X.split f g) = X.opHere x f * X.opAway x g) →
    ∀ f : D.symmetric σ, X.endo hs x f = T.levi f ∧ X.op hs x f = T.twisted f ∧
      (1 / 8 : ℂ) * (X.endo hs x f - X.op hs x f) =
        (1 / 4 : ℂ) * T.negativeTrace f

/-- Prove the companion trace formula and its nonnegative character expansion,
and identify the component values by checking the two traces on products. -/
def CompanionTraceStatement : Prop :=
  HilbertSumTraceStatement.{z,k} →
  (∀ {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (T : CompanionAction.{z} M Q),
    T.Formula ∧ ∀ D : T.Decomposition.{_,k}, T.Characters D) ∧
  CompanionAction.ComponentIdentification.{u,v,z}

end Langlands.Stabilization.StandardModel
