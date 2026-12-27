import Langlands.Stabilization.Global.HeckeSelectedFactors
import Langlands.Stabilization.StandardModel.FamilyHecke
import Langlands.Stabilization.StandardModel.FamilyCompanionTensor

/-! # Comparison at cofinal levels for the ordinary and companion traces -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁

namespace FamilyTraces

section
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {I : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (H : HeckeSystem Z I) (datum : I → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
  {D : ComponentTerms.{0,0}} {B : SpectralSide.{0,0,i,i} D}
  {P : PlaceExpansion.{0,0,0,0,t,l,k} D} {q : Place F} {e : I}
  (Y : FamilySystem.AtPlace.{w,i,0,0,0,0,0,t,l,k,y} (H.family datum ell σ) e q P)
  (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} (H.family datum ell σ) B)

/-- Place data for the comparison. The local occurrences concern individual
restrictions. The input localization's initial label map is immaterial. -/
def FactorPlaces : Prop :=
  ∀ (j : I) (V : Finset (Place F)),
    ∃ K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y₁,i,0} T.positive,
      V ⊆ K.S ∧ j ∈ K.U ∧ K.B.source.K = Z.U.K ∧ H.active (finitePlacesIn K.S) ⊆ K.U ∧
      (∀ b : K.U, (H.Y b.val).V ⊆ finitePlacesIn K.S ∧
        ∀ p ∉ finitePlacesIn K.S, (K.B.target b).K p = (H.Y b.val).U.K p) ∧
      ∃ (C : ∀ b, K.CompactCoordinates b) (central : ∀ v, (K.R v).J → Prop),
        K.CoordinateData C ∧ K.SingleFactors C ∧ K.RowData.{w,i,i,0,d,a₁,b₁,c₁,y₁,t₁} central ∧
        ∀ (hq : q ∈ K.S) (he : e ∈ K.U), ∀ τ, ¬P.trivialR τ →
          let v : K.S := ⟨q,hq⟩
          (K.R v).Placed.{d,a₁,b₁,c₁,y,t₁,y₁} (central v) (Y.basis τ)
            (fun X => K.target v ⟨e,he⟩ (X.val (K.loc v ⟨e,he⟩)))

end
end FamilyTraces

open FamilyTraces

/-- The selection, tensor and unitary summand results used on the two sides. -/
structure FamilyCofinalLemmas : Prop where
  select : HeckeSelectedFactorsStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁,t₁}
  factors : SelectedFactorLemmas.{w,i,i,0,d,a₁,b₁,c₁,y₁,t₁}
  discrete : HeckeDiscreteTensorStatement.{u,i,w,d,a₁,b₁,c₁,y₁,i,0}
  uniform : HeckeUniformSphericalStatement.{0}
  companion : FamilyCompanionTensorStatement.{v,r,w,i,i,i,i,0,i,d,a₁,b₁,c₁,y₁,0}

/-- The two cofinality implications at one distinguished place. -/
def FamilyTraces.CofinalAt (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D) (U₀ : Finset J.simple) (cov : Covers J t₀ c₀ U₀)
    (he : Function.Surjective (J.system.member e.val))
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q) : Prop :=
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    ∀ π : J.Models t₀ c₀, let T := expansion J t₀ c₀ U₀ hs ha e.val he X cov π
    (FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ Y T →
      B.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} J.datum J.ell J.σ Y T) ∧
    ∀ (b : E) (U : CompanionAction.{0} (T.volume b) ((B.Y b).D.symmetric (J.σ b)))
      {W' : Type v} [Group W'] {L' : MatrixLGroup W'} {R' : Type r} [Group R']
      {ψ' : ParameterImage L' R'} {p' : FinitePlace F}
      (X' : ComponentForms ψ' (B.Y b).D (J.σ b) p') (x : ψ'.Components)
      (D : U.Decomposition.{0,i}), IsConnectedReductive (B.Y b).G → U.induction.PreservesInner →
      ∃ π' : FamilyCompanion.Models T b U D, FamilyCompanion.OnSummands T b U D π' ∧
        let T' := FamilyCompanion.expansion T b U hs X' x D π'
        FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ Y T' →
        B.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} J.datum J.ell J.σ Y T'

/-- The ordinary expansion and the expansion enlarged by the negative
summands admit cofinal comparison rows given the individual place data.
The companion models can be fixed before any choice of place data. -/
def FamilyCofinalStatement : Prop :=
  FamilyCofinalLemmas.{u,i,w,v,r,d,a₁,b₁,c₁,y₁,t₁} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D) (U₀ : Finset J.simple) (cov : Covers J t₀ c₀ U₀)
    (he : Function.Surjective (J.system.member e.val))
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q),
    (∀ b, (B.Y b).D.X = ⊥) →
    (∀ b : J.simple, (J.stage b).D.Covers (B.M b.val).T.transfer.val t₀ c₀) →
    FamilyTraces.CofinalAt.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} hs ha J e t₀ c₀ U₀ cov he X Q

end Langlands.Stabilization.StandardModel
