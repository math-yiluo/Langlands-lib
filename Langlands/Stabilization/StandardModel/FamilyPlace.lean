import Langlands.Stabilization.StandardModel.CriticalPlace

/-! # Supplementary vanishing at a critical place of a compatible family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Coefficient Global Global.HeckeData ParameterImage

universe u v i t r k y w b l m j n z

namespace FamilyPlace

/-- The assertions at a single place for the given spectral side. -/
structure Ready {C : ComponentTerms.{0,0}} (B : SpectralSide.{0,0,m,j} C)
    (P : PlaceExpansion.{0,0,0,0,t,r,k} C) : Prop where
  generic : C.Generic
  embeds : B.Embeds
  factorizes : P.Factorizes
  expands : P.Expands
  trivialOnlyAtOne : P.TrivialOnlyAtOne
  regular : P.Regular C.ell
  supplementary : B.SupplementaryVanishing P

end FamilyPlace

/-- Use the packet and the leading orbit probes for the same family and the
same place. A critical identity forces every coefficient in the presentation
to vanish, including those in any additional companion piece. -/
def FamilyPlaceStatement : Prop :=
  CriticalPlaceStatement.{u,v,i,t,r,k,y} → TwoPlaceProductStatement →
  LiftedPacketStatement.{t,r,k,y} → OperatorTraceLinearityStatement.{y} →
  CriticalComponentsStatement.{u,v,i} → ComponentSignsStatement.{u,v,i} →
  TorusEllipticStatement.{i} →
  SupplementaryTracesStatement.{w,b,l,0,0,m,j,0,0,t,r,k,n,z,y} →
  LeadingOrbitSumsStatement.{n,n,0,0,0} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    {W : Type u} [Group W] {L : MatrixLGroup W} {R : Type v} [Group R]
    {ψ : ParameterImage L R} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {p : FinitePlace F} {q : Place F}
    {U : Type w} [Group U] [TopologicalSpace U] {N : TwistedMatrixLGroup U}
    {a : U → ComplexGL N.n} (A : FamilySystem.{w,b,l} D N a) (e : A.E)
    (X : ComponentForms ψ (A.H e) (A.σ e) p) (V : CriticalPlace.{u,v,t,r,k,y} X q)
    {I : Type i} [Fintype I] {S : Signs I} (d : Determinants S ψ)
    (B : SpectralSide.{0,0,m,j} (X.terms hs ha)) (E : A.Expansion.{w,b,l,0,0,m,j,n,z} B),
    ψ.Generic → X.Identities hs ha → V.Realizes → V.packet.Spectrum → V.packet.RelativeLabels →
    Finite ψ.scalars → Rotations d → V.KernelCondition d →
    (∀ Y, B.member Y = A.member e (E.families Y)) → Function.Surjective (A.member e) →
    E.Presents → E.Bounded →
    (∀ ε, V.packet.Expansions ε → E.Isolates (V.expansion hs ha ε)) →
    (∀ T : Finset V.packet.T, ∀ τ ∈ T, ∃ f, ∀ ρ ∈ T,
      (V.packet.basis ρ).value f = if ρ = τ then 1 else 0) →
    ∃ ε, V.packet.Expansions ε ∧ FamilyPlace.Ready B (V.expansion hs ha ε) ∧
      ∀ c : ℂ, (∀ Y, B.lhs Y = c * (X.terms hs ha).signedSum (X.terms hs ha).ell (B.member Y)) →
        ∀ l, E.c l = 0

end Langlands.Stabilization.StandardModel
