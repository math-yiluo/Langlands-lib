import Langlands.Stabilization.StandardModel.FamilyLocalVanishing
import Langlands.Stabilization.StandardModel.FamilyPlace
import Langlands.Stabilization.StandardModel.DoubledFamilies
import Langlands.Stabilization.Global.SimpleJoint
import Langlands.Stabilization.Global.HeckeSeparation

/-! # Place comparison for the discrete family and its companion enlargement -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
open Endoscopy.Tempered.WeakGlobalization Coefficient Global.HeckeData ParameterImage
open FamilyTraces

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g b z h

/-- Projection, separation, spectral comparison and one-place expansion results. -/
structure FamilyComparisonLemmas : Prop where
  nonzero : HeckeNonzeroStatement.{0}
  occurrence : HeckeFactorOccurrenceStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁}
  detection : HeckeFactorDetectionStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁}
  vanishing : FamilyVanishingStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g}
  vanishingLemmas : FamilyVanishingLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g}
  localVanishing : FamilyLocalVanishingStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g}
  separation : HeckeSeparationStatement
  joint : SimpleJointStatement.{u,i,w,b,z,i,i}
  jointLemmas : SimpleJointLemmas.{u,i,w,b,z,i,i}
  critical : CriticalPlaceStatement.{v,r,h,t,l,k,y}
  products : TwoPlaceProductStatement
  lifted : LiftedPacketStatement.{t,l,k,y}
  linearity : OperatorTraceLinearityStatement.{y}
  components : CriticalComponentsStatement.{v,r,h}
  signs : ComponentSignsStatement.{v,r,h}
  torus : TorusEllipticStatement.{h}

/-- A single choice of expansion works for the ordinary sum and every
companion at the identity component, on the same space of families. -/
def FamilyComparisonStatement : Prop :=
  FamilyComparisonLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g,b,z,h} →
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
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q)
    {I : Type h} [Fintype I] {S : Signs I} (δ : Determinants S ψ),
    B.Admissible → B.SymmetricTransfer J.σ → IsConnectedReductive Z.G → Z.D.X = ⊥ →
    (∀ j : J.simple, ∃ T : J.system.BlockRealization j.val (fun _ => .refl _),
      SimpleSpectrum.JointData Z.D (B.Y j.val).D (J.σ j.val) T.joint ∧
      ∀ p, T.ClassicalAt.{i,w,b,z} p) →
    res.SpectralBounds t₀ c₀ → (∀ j, (B.Y j).D.X = ⊥) →
    (∀ j : J.simple, (J.stage j).D.Covers (B.M j.val).T.transfer.val t₀ c₀) →
    (∀ j, IsConnectedReductive (B.Y j).G) → (∀ j x, (B.Y j).D.θ x = x) →
    (∀ j v, Function.Involutive (J.σ j v)) →
    ψ.Generic → X.Identities hs ha → Q.Realizes → Q.packet.Spectrum → Q.packet.RelativeLabels →
    Finite ψ.scalars → Rotations δ → Q.KernelCondition δ →
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    ComparisonPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ J.volume Y →
    ∀ U, Nonempty (InducingSeries.{t,y,y₁,t₁,g} Y.basis U) →
    ∃ he : Function.Surjective (J.system.member e.val), ∃ ε, Q.packet.Expansions ε ∧
      let H := families J t₀ c₀ U₀ hs ha e.val he X
      FamilyPlace.Ready H.spectral (Q.expansion hs ha ε) ∧
      ∀ (j : J.simple) (Uᵥ : CompanionAction.{0} (J.volume j.val) ((B.Y j.val).D.symmetric (J.σ j.val)))
        {Wᵥ : Type v} [Group Wᵥ] {Lᵥ : MatrixLGroup Wᵥ} {Rᵥ : Type r} [Group Rᵥ]
        {ψᵥ : ParameterImage Lᵥ Rᵥ} {pᵥ : FinitePlace F}
        (Xᵥ : ComponentForms ψᵥ (B.Y j.val).D (J.σ j.val) pᵥ)
        (_D : Uᵥ.Decomposition.{0,i}), Uᵥ.induction.PreservesInner →
        (∀ d : (B.Y j.val).D.Bound, ∃ S : Submodule ℂ Uᵥ.induction.V, FiniteDimensional ℂ S ∧
          ∀ f : J.system.Test j.val, (B.Y j.val).D.HasBound d f.val → ∀ x, Uᵥ.induction.act f x ∈ S) →
        (∀ f g, Uᵥ.levi ((B.Y j.val).D.prodAt (J.σ j.val) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.endoHere 1 f * Xᵥ.endoAway 1 g) →
        (∀ f g, Uᵥ.twisted ((B.Y j.val).D.prodAt (J.σ j.val) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.opHere 1 f * Xᵥ.opAway 1 g) →
        Function.Surjective (J.system.member j.val) ∧ (∀ f, Xᵥ.endo hs 1 f = Uᵥ.levi f) ∧
        FamilyPlace.Ready (H.spectralWith (DoubledFamilies.extra H (Xᵥ.terms hs ha)
          (J.system.member j.val) Uᵥ.levi)) (Q.expansion hs ha ε)

end Langlands.Stabilization.StandardModel
