import Langlands.Stabilization.StandardModel.FamilyCompanion
import Langlands.Stabilization.Global.HeckeFamily
import Langlands.Stabilization.Global.HeckeDiscreteTensor
import Langlands.Stabilization.Global.HeckeUniformSpherical
import Langlands.Stabilization.Global.SupplementaryProducts

/-! # Spherical support after adding the companion piece -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i m j k z b d a₁ b₁ c₁ y r

namespace FamilyCompanion

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,0} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,i,0,0,0,m,j,k,z} A Q.spectral) (e : A.E)
    (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    (B : T.Decomposition.{z,b}) (π : Models E e T B)

/-- The model actions are unitarily equivalent to the specified summands. -/
def OnSummands : Prop :=
  ∀ l, (π.rep l).PreservesInner ∧
    ∃ f : (π.rep l).V ≃ₗᵢ[ℂ] ↥(B.W l), ∀ g x, f ((π.rep l).π g x) = B.π l g (f x)

/-- Keep all place data and restrict the labels to the ordinary occurrences. -/
def ordinary {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (A.H e) (A.σ e) p)
    (x : ψ.Components)
    (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,max k b,z}
      (expansion E e T hs X x B π).positive) :
    FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,k,z} E.positive where
  τ := K.τ
  S := K.S
  U := K.U
  B := K.B
  system := K.system
  loc := K.loc
  source := K.source
  target := K.target
  restrictRow := K.restrictRow
  P := K.P
  R := K.R
  active := {l | Sum.inl l ∈ K.active}
  unramified l := K.unramified ⟨Sum.inl l.val, l.property⟩
  label l := K.label ⟨Sum.inl l.val, l.property⟩
  coordinate l := K.coordinate ⟨Sum.inl l.val, l.property⟩

end FamilyCompanion

open FamilyCompanion

/-- A single choice of companion models and a finite exceptional set work at
all larger localizations with matching levels. The active companion labels
need only include the summands with nonzero outside fixed space. -/
def FamilyCompanionTensorStatement : Prop :=
  HeckeOutsideHaarStatement → HeckeUniformSphericalStatement.{z} →
  HeckeDiscreteTensorStatement.{r,i,w,d,a₁,b₁,c₁,y,max k b,z} →
  HeckeSphericalTensorStatement.{z,c₁} → HeckePureTensorsStatement.{z,c₁} →
  HeckeSphericalCopyStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {I : Type i}
    {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {H : HeckeSystem Z I} {datum : I → EndoscopicDatum L a}
    {ell : ∀ i, (datum i).IsElliptic} {σ : ∀ i, HeckeData.Symmetries F (H.Y i).G}
    {C : ComponentTerms.{0,0}} {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,i,0,0,0,m,j,k,z} (H.family datum ell σ) Q.spectral)
    (e : I) [LocallyOfFiniteType (H.Y e).G.X.hom]
    (T : CompanionAction.{z} (E.volume e) ((H.Y e).D.symmetric (σ e)))
    (B : T.Decomposition.{z,b}),
    IsConnectedReductive (H.Y e).G → (H.Y e).D.X = ⊥ → T.induction.PreservesInner →
    ∃ (π : Models E e T B) (U : Finset (FinitePlace F)), OnSummands E e T B π ∧ (H.Y e).V ⊆ U ∧
    ∀ {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
      {ψ : ParameterImage M R} {p : FinitePlace F}
      (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (H.Y e).D (σ e) p)
      (x : ψ.Components)
      (K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y,max k b,z}
        (expansion E e T hs X x B π).positive),
      (ordinary E e T B π hs X x K).SphericalSupport →
      (∀ he : e ∈ K.U, U ⊆ finitePlacesIn K.S ∧
        (∀ q ∉ finitePlacesIn K.S, (K.B.target ⟨e, he⟩).K q = (H.Y e).U.K q) ∧
        ∀ l, (∃ v : B.W l, v ≠ 0 ∧ ∀ g ∈ (K.B.target ⟨e, he⟩).outsideUnits, B.π l g v = v) →
          Sum.inr l ∈ K.active) →
      K.SphericalSupport ∧ ∀ P : ∀ i, K.CompactCoordinates i, K.LocalProducts P →
        ∃ R : K.TensorModel, R.C = P

end Langlands.Stabilization.StandardModel
