import Langlands.Stabilization.StandardModel.FamilyCofinal
import Langlands.Stabilization.Global.InducingSeries

/-! # Vanishing of the selected discrete spectrum and the negative companion space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

/-- Local induction, cofinal place comparison and the two trace presentations. -/
structure FamilyVanishingLemmas : Prop where
  inducing : InducingSeriesStatement.{w,i,0,0,0,0,t,l,k,y,y₁,t₁,g}
  cofinal : FamilyCofinalStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁}
  factors : FamilyCofinalLemmas.{u,i,w,v,r,d,a₁,b₁,c₁,y₁,t₁}
  probes : FamilyHeckeStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g}
  hecke : FamilyHeckeLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g}

namespace FamilyTraces

/-- Test a specified expression on all compatible families with decomposable
member. The conclusion includes all tests of each selected discrete operator. -/
def Vanishes {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D)
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    {X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p} (Q : CriticalPlace.{v,r,t,l,k,y} X q)
    (lhs : J.system.Fam → ℂ) (extra : Prop) : Prop :=
  ∀ (S : Finset Q.packet.T) (d : Q.packet.T → (B.Y e.val).D.awayTests (J.σ e.val) q → ℂ),
    (∀ τ ∈ S, (Q.packet.basis τ).lift ∈ (Q.packet.basis τ).Z → ∀ g, d τ g = 0) →
    (∀ Y f g, J.system.member e.val Y = (B.Y e.val).D.prodAt (J.σ e.val) q Q.split f g →
      lhs Y = ∑ τ ∈ S, d τ g * (Q.packet.basis τ).value f) →
    (∀ j : J.simple, J.fibre t₀ c₀ j = ∅ ∧
      ∀ f, operatorTrace ((J.stage j).D.operator (B.M j.val).T.transfer.val t₀ c₀ f) = 0) ∧
    (∀ τ ∈ S, ∀ g, d τ g = 0) ∧ extra

end FamilyTraces
open FamilyTraces

/-- A supplementary identity annihilates every selected isotypic fibre and,
for the enlarged sum, forces the normalized involution to be the identity. -/
def FamilyVanishingStatement : Prop :=
  FamilyVanishingLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D) (U₀ : Finset J.simple) (cov : Covers J t₀ c₀ U₀)
    (res : J.Resolutions)
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q),
    B.Admissible → B.SymmetricTransfer J.σ → J.system.Lifts e.val → res.SpectralBounds t₀ c₀ →
    (∀ b, (B.Y b).D.X = ⊥) →
    (∀ b : J.simple, (J.stage b).D.Covers (B.M b.val).T.transfer.val t₀ c₀) →
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    ∀ U, Nonempty (InducingSeries.{t,y,y₁,t₁,g} Y.basis U) →
    ∃ he : Function.Surjective (J.system.member e.val), Nonempty (J.Models t₀ c₀) ∧
    ∀ π : J.Models t₀ c₀, let T := expansion J t₀ c₀ U₀ hs ha e.val he X cov π
      (FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ Y T →
        (∀ π', FamilyProbes hs ha (A := J.system) (e := e.val) Q
          (expansion J t₀ c₀ U₀ hs ha e.val he X cov π')) ∧
        Vanishes J e t₀ c₀ Q (fun A => ∑' j, J.traced t₀ c₀ j A) True) ∧
      ∀ (b : E) (Uᵥ : CompanionAction.{0} (T.volume b) ((B.Y b).D.symmetric (J.σ b)))
        {Wᵥ : Type v} [Group Wᵥ] {Lᵥ : MatrixLGroup Wᵥ} {Rᵥ : Type r} [Group Rᵥ]
        {ψᵥ : ParameterImage Lᵥ Rᵥ} {pᵥ : FinitePlace F}
        (Xᵥ : ComponentForms ψᵥ (B.Y b).D (J.σ b) pᵥ) (xᵥ : ψᵥ.Components)
        (D : Uᵥ.Decomposition.{0,i}), IsConnectedReductive (B.Y b).G → Uᵥ.induction.PreservesInner →
        J.system.Lifts b → FamilyCompanion.FiniteRange T b Uᵥ →
        (∀ f g, Uᵥ.levi ((B.Y b).D.prodAt (J.σ b) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.endoHere xᵥ f * Xᵥ.endoAway xᵥ g) →
        (∀ f g, Uᵥ.twisted ((B.Y b).D.prodAt (J.σ b) (.inr pᵥ) Xᵥ.split f g) =
          Xᵥ.opHere xᵥ f * Xᵥ.opAway xᵥ g) →
        ∃ πᵥ : FamilyCompanion.Models T b Uᵥ D, FamilyCompanion.OnSummands T b Uᵥ D πᵥ ∧
          let Tᵥ := FamilyCompanion.expansion T b Uᵥ hs Xᵥ xᵥ D πᵥ
          FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} B J.datum J.ell J.σ Y Tᵥ →
          (∀ π', let T' := expansion J t₀ c₀ U₀ hs ha e.val he X cov π'
            ∀ πᵥ' : FamilyCompanion.Models T' b Uᵥ D, FamilyProbes hs ha (A := J.system) (e := e.val) Q
              (FamilyCompanion.expansion T' b Uᵥ hs Xᵥ xᵥ D πᵥ')) ∧
          Vanishes J e t₀ c₀ Q (fun A => (∑' j, J.traced t₀ c₀ j A) +
            (1 / 8 : ℂ) * (Uᵥ.levi (J.system.member b A) - Uᵥ.twisted (J.system.member b A)))
            (IsEmpty D.I ∧ Uᵥ.negative = ⊥ ∧ Uᵥ.R = 1 ∧ ∀ f, Xᵥ.endo hs xᵥ f = Xᵥ.op hs xᵥ f)

end Langlands.Stabilization.StandardModel
