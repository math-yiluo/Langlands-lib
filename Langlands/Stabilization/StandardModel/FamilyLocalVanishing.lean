import Langlands.Stabilization.StandardModel.FamilyVanishing
import Langlands.Stabilization.Global.HeckeFactorDetection
import Langlands.Stabilization.Global.HeckeNonzero

/-! # A common system of local data for both vanishing arguments -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

namespace FamilyTraces

section
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {I : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (H : HeckeSystem Z I) (datum : I → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
  (m : ∀ e, HaarData (AdelicGroupPoints F (H.Y e).G))

/-- The localization interface records Haar measures and a global index set.
Use the specified measures and no global labels to state local hypotheses. -/
def unlabelled : FamilySystem.PositiveExpansion.{w,i,0,i,0} (H.family datum ell σ) where
  volume := m
  I := PEmpty
  coord := PEmpty.elim
  rep l := PEmpty.elim l
  irreducible l := PEmpty.elim l
  c := PEmpty.elim
  nonneg l := PEmpty.elim l

variable {D : ComponentTerms.{0,0}} {P : PlaceExpansion.{0,0,0,0,t,l,k} D} {q : Place F} {e : I}
  (Y : FamilySystem.AtPlace.{w,i,0,0,0,0,0,t,l,k,y} (H.family datum ell σ) e q P)

/-- Orbital rows and exhaustive local spectra at cofinal sets of places.
No global occurrences or global-to-local spectral labels are specified. -/
def ComparisonPlaces : Prop :=
  ∀ (j : I) (V : Finset (Place F)),
    ∃ K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y₁,i,0}
      (unlabelled H datum ell σ m),
      V ⊆ K.S ∧ j ∈ K.U ∧ K.B.source.K = Z.U.K ∧ H.active (finitePlacesIn K.S) ⊆ K.U ∧
      (∀ b : K.U, (H.Y b.val).V ⊆ finitePlacesIn K.S ∧
        ∀ p ∉ finitePlacesIn K.S, (K.B.target b).K p = (H.Y b.val).U.K p) ∧
      ∃ (C : ∀ b, K.CompactCoordinates b) (central : ∀ v, (K.R v).J → Prop),
        K.CoordinateData C ∧
        (∀ v b, (K.P v).Exhausts.{0,d,a₁,b₁,c₁} (K.loc v b)) ∧
        K.RowData.{w,i,i,0,d,a₁,b₁,c₁,y₁,t₁} central ∧
        ∀ (hq : q ∈ K.S) (he : e ∈ K.U), ∀ τ, ¬P.trivialR τ →
          let v : K.S := ⟨q,hq⟩
          (K.R v).Placed.{d,a₁,b₁,c₁,y,t₁,y₁} (central v) (Y.basis τ)
            (fun X => K.target v ⟨e,he⟩ (X.val (K.loc v ⟨e,he⟩)))

end
end FamilyTraces

open FamilyTraces

/-- Apply one system of local data to the actual discrete traces, with or
without the negative part of a companion induction. -/
def FamilyLocalVanishingStatement : Prop :=
  HeckeNonzeroStatement.{0} → HeckeFactorOccurrenceStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁} →
  HeckeFactorDetectionStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁} →
  FamilyVanishingStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} →
  FamilyVanishingLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D) (U₀ : Finset J.simple) (_cov : Covers J t₀ c₀ U₀)
    (res : J.Resolutions)
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q),
    B.Admissible → B.SymmetricTransfer J.σ → J.system.Lifts e.val → res.SpectralBounds t₀ c₀ →
    (∀ b, (B.Y b).D.X = ⊥) →
    (∀ b : J.simple, (J.stage b).D.Covers (B.M b.val).T.transfer.val t₀ c₀) →
    (∀ b, (B.Y b).D.SeparatesIdentity (J.σ b)) →
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    ComparisonPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ J.volume Y →
    ∀ U, Nonempty (InducingSeries.{t,y,y₁,t₁,g} Y.basis U) →
    Vanishes J e t₀ c₀ Q (fun A => ∑' j, J.traced t₀ c₀ j A) True ∧
      ∀ (b : E) (Uᵥ : CompanionAction.{0} (J.volume b) ((B.Y b).D.symmetric (J.σ b)))
        {Wᵥ : Type v} [Group Wᵥ] {Lᵥ : MatrixLGroup Wᵥ} {Rᵥ : Type r} [Group Rᵥ]
        {ψᵥ : ParameterImage Lᵥ Rᵥ} {pᵥ : FinitePlace F}
        (Xᵥ : ComponentForms ψᵥ (B.Y b).D (J.σ b) pᵥ) (xᵥ : ψᵥ.Components)
        (D : Uᵥ.Decomposition.{0,i}), IsConnectedReductive (B.Y b).G → Uᵥ.induction.PreservesInner →
        J.system.Lifts b →
        (∀ d : (B.Y b).D.Bound, ∃ S : Submodule ℂ Uᵥ.induction.V, FiniteDimensional ℂ S ∧
          ∀ f : J.system.Test b, (B.Y b).D.HasBound d f.val → ∀ x, Uᵥ.induction.act f x ∈ S) →
        (∀ f g, Uᵥ.levi ((B.Y b).D.prodAt (J.σ b) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.endoHere xᵥ f * Xᵥ.endoAway xᵥ g) →
        (∀ f g, Uᵥ.twisted ((B.Y b).D.prodAt (J.σ b) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.opHere xᵥ f * Xᵥ.opAway xᵥ g) →
          Vanishes J e t₀ c₀ Q (fun A => (∑' j, J.traced t₀ c₀ j A) +
            (1 / 8 : ℂ) * (Uᵥ.levi (J.system.member b A) - Uᵥ.twisted (J.system.member b A)))
            (IsEmpty D.I ∧ Uᵥ.negative = ⊥ ∧ Uᵥ.R = 1 ∧ ∀ f, Xᵥ.endo hs xᵥ f = Xᵥ.op hs xᵥ f)

end Langlands.Stabilization.StandardModel
