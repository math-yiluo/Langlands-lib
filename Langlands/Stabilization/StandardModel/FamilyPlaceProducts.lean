import Langlands.Stabilization.StandardModel.FamilyPlace
import Langlands.Stabilization.StandardModel.FamilyCompanion
import Langlands.Stabilization.Global.SupplementaryProducts

/-! # Localized products at the critical place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Coefficient Global Global.HeckeData ParameterImage

universe u v i t r k y w b l m j n z d a₁ b₁ c₁ y₁ N g n₁

namespace FamilyPlace

/-- Changing the models of the compressed operators does not change which
place expansions are isolated by the augmented spectral side. -/
def ModelIndependence : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,b,l} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,b,l,0,0,m,j,n,z} A Q.spectral) (e : A.E)
    (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (A.H e) (A.σ e) p)
    (x : ψ.Components) (B : T.Decomposition.{z,n₁})
    (π π' : FamilyCompanion.Models E e T B) (P : PlaceExpansion.{0,0,0,0,t,r,k} C),
    (FamilyCompanion.expansion E e T hs X x B π).Isolates P →
      (FamilyCompanion.expansion E e T hs X x B π').Isolates P

/-- A cover by products through the place with the supplementary traces
identified on their local factors. Only the unchanged packet basis and
triviality predicate enter this condition. -/
def Covered (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {R : Type v} [Group R]
    {ψ : ParameterImage L R} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {p : FinitePlace F} {q : Place F}
    {U : Type w} [Group U] [TopologicalSpace U] {N : TwistedMatrixLGroup U}
    {a : U → ComplexGL N.n} (A : FamilySystem.{w,b,l} D N a) (e : A.E)
    (X : ComponentForms ψ (A.H e) (A.σ e) p) (V : CriticalPlace.{u,v,t,r,k,y} X q)
    (B : SpectralSide.{0,0,m,j} (X.terms hs ha)) (E : A.Expansion.{w,b,l,0,0,m,j,n,z} B) : Prop :=
  ∀ l' : E.I, ∃ H : FamilySystem.Expansion.AtLocalization.{w,b,l,0,0,m,j,0,0,t,r,k,n,z,y,d,a₁,b₁,c₁,y₁,N}
    (CriticalPlace.atMember hs ha A e V (fun _ => 1)) E, l' ∈ H.K.active

end FamilyPlace

/-- One covering and one set of standard character realizations suffice for
all relative characters. This also gives the critical comparison for any
bounded presentation with those localizations. -/
def FamilyPlaceProductsStatement : Prop :=
  FamilyPlace.ModelIndependence.{u,v,t,r,k,w,b,l,m,j,n,z,n₁} ∧
  (SupplementaryProductsStatement.{w,b,l,0,0,m,j,0,0,t,r,k,n,z,y,d,a₁,b₁,c₁,y₁,N,g} →
  SupplementaryLemmas.{w,b,l,0,0,m,j,0,0,t,r,k,n,z,y,d,a₁,b₁,c₁,y₁,N,g} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {R : Type v} [Group R]
    {ψ : ParameterImage L R} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {p : FinitePlace F} {q : Place F}
    {U : Type w} [Group U] [TopologicalSpace U] {N : TwistedMatrixLGroup U}
    {a : U → ComplexGL N.n} (A : FamilySystem.{w,b,l} D N a) (e : A.E)
    (X : ComponentForms ψ (A.H e) (A.σ e) p) (V : CriticalPlace.{u,v,t,r,k,y} X q)
    (B : SpectralSide.{0,0,m,j} (X.terms hs ha)) (E : A.Expansion.{w,b,l,0,0,m,j,n,z} B),
    (∀ Y, B.member Y = A.member e (E.families Y)) → E.Bounded →
    FamilyPlace.Covered.{u,v,t,r,k,y,w,b,l,m,j,n,z,d,a₁,b₁,c₁,y₁,N} hs ha A e X V B E →
    FamilySystem.AtPlace.StandardModels.{w,b,l,0,0,0,0,t,r,k,y,g}
      (CriticalPlace.atMember hs ha A e V (fun _ => 1)) →
    (∀ ε, V.packet.Expansions ε → E.Isolates (V.expansion hs ha ε)) ∧
    (∀ T : Finset V.packet.T, ∀ τ ∈ T, ∃ f, ∀ ρ ∈ T,
      (V.packet.basis ρ).value f = if ρ = τ then 1 else 0) ∧
    (FamilyPlaceStatement.{u,v,i,t,r,k,y,w,b,l,m,j,n,z} →
    CriticalPlaceStatement.{u,v,i,t,r,k,y} → TwoPlaceProductStatement →
    LiftedPacketStatement.{t,r,k,y} → OperatorTraceLinearityStatement.{y} →
    CriticalComponentsStatement.{u,v,i} → ComponentSignsStatement.{u,v,i} →
    TorusEllipticStatement.{i} →
    ∀ {I : Type i} [Fintype I] {S : Signs I} (d₀ : Determinants S ψ),
    ψ.Generic → X.Identities hs ha → V.Realizes → V.packet.Spectrum → V.packet.RelativeLabels →
    Finite ψ.scalars → Rotations d₀ → V.KernelCondition d₀ →
    Function.Surjective (A.member e) → E.Presents →
    ∃ ε, V.packet.Expansions ε ∧ FamilyPlace.Ready B (V.expansion hs ha ε) ∧
      ∀ c : ℂ, (∀ Y, B.lhs Y = c * (X.terms hs ha).signedSum (X.terms hs ha).ell (B.member Y)) →
        ∀ l, E.c l = 0))

end Langlands.Stabilization.StandardModel
