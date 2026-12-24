import Langlands.Stabilization.Global.HeckeFamilyCount
import Langlands.Stabilization.Global.HeckeSupplementary
import Langlands.Stabilization.StandardModel.FamilyTraces
import Langlands.Stabilization.StandardModel.FamilyCompanion
import Langlands.Stabilization.StandardModel.CriticalPlace

/-! # Supplementary vanishing for the discrete traces and the companion -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

/-- Results for the discrete expansion, the companion trace and the local
products on this Hecke system. -/
structure FamilyHeckeLemmas : Prop where
  family : HeckeFamilyStatement.{w,i,0,0,0,i,i}
  levels : HeckeLevelsStatement
  projection : FamilyProjectionStatement.{w,i,0,0,0,i,i}
  weights : HeckeWeightsStatement.{u,i,w}
  multiplicity : HeckeMultiplicityStatement.{0}
  traces : FamilyTracesStatement.{u,i,w,v,r}
  companion : FamilyCompanionStatement.{v,r,w,i,0,i,i,i,0,i}
  negative : CompanionTraceStatement.{v,r,0,i}
  hilbert : HilbertSumTraceStatement.{0,i}
  hecke : HeckeSupplementaryStatement.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁,g}
  localize : HeckeSupplementaryLemmas.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁,g}
  products : SupplementaryProductsStatement.{w,i,0,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,d,g}
  supplementary : SupplementaryLemmas.{w,i,0,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,d,g}

/-- The probes concern the given expansion. The vanishing of the pieces
and of all supplementary coefficients concerns the spectral side itself. -/
structure FamilyProbes (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a} {e : A.E}
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    {X : ComponentForms ψ (A.H e) (A.σ e) p} (Q : CriticalPlace.{v,r,t,l,k,y} X q)
    {B : SpectralSide.{0,0,i,i} (X.terms hs ha)}
    (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} A B) : Prop where
  embeds : B.Embeds
  isolates : ∀ ε, T.Isolates (Q.expansion hs ha ε)
  interpolation : ∀ S : Finset Q.packet.T, ∀ τ ∈ S, ∃ f, ∀ ρ ∈ S,
    (Q.packet.basis ρ).value f = if ρ = τ then 1 else 0
  supplementary : ∀ ε, B.SupplementaryVanishing (Q.expansion hs ha ε)
  weights : ∀ ε, let P := Q.expansion hs ha ε
    ∀ (S : Finset P.T) (d : P.T → P.Hw → ℂ),
      (∀ τ ∈ S, P.trivialR τ → ∀ g, d τ g = 0) →
      (∀ Y f g, B.member Y = P.prod f g → B.lhs Y = ∑ τ ∈ S, d τ g * P.Θ τ f) →
      ∀ j, T.c j = 0

open FamilyTraces

/-- Model-independent probes on the two spectral sides, conditional on the
corresponding cofinal row data and, for the second side, the companion. -/
def FamilyTraces.ProbesAt (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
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
    (B.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} J.datum J.ell J.σ Y T →
      ∀ π', FamilyProbes hs ha (A := J.system) (e := e.val) Q
        (expansion J t₀ c₀ U₀ hs ha e.val he X cov π')) ∧
    ∀ (v₀ : E) (Uᵥ : CompanionAction.{0} (T.volume v₀) ((B.Y v₀).D.symmetric (J.σ v₀)))
      {Wᵥ : Type v} [Group Wᵥ] {Lᵥ : MatrixLGroup Wᵥ} {Rᵥ : Type r} [Group Rᵥ]
      {ψᵥ : ParameterImage Lᵥ Rᵥ} {pᵥ : FinitePlace F}
      (Xᵥ : ComponentForms ψᵥ (B.Y v₀).D (J.σ v₀) pᵥ) (xᵥ : ψᵥ.Components)
      (Bᵥ : Uᵥ.Decomposition.{0,i}) (πᵥ : FamilyCompanion.Models T v₀ Uᵥ Bᵥ),
      J.system.Lifts v₀ → FamilyCompanion.FiniteRange T v₀ Uᵥ →
      (∀ f g, Uᵥ.levi ((B.Y v₀).D.prodAt (J.σ v₀) (.inr pᵥ) Xᵥ.split f g) =
        Xᵥ.endoHere xᵥ f * Xᵥ.endoAway xᵥ g) →
      (∀ f g, Uᵥ.twisted ((B.Y v₀).D.prodAt (J.σ v₀) (.inr pᵥ) Xᵥ.split f g) =
        Xᵥ.opHere xᵥ f * Xᵥ.opAway xᵥ g) →
      B.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} J.datum J.ell J.σ Y
        (FamilyCompanion.expansion T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ πᵥ) →
      ∀ π', let T' := expansion J t₀ c₀ U₀ hs ha e.val he X cov π'
        ∀ πᵥ' : FamilyCompanion.Models T' v₀ Uᵥ Bᵥ,
        FamilyProbes hs ha (A := J.system) (e := e.val) Q
          (FamilyCompanion.expansion T' v₀ Uᵥ hs Xᵥ xᵥ Bᵥ πᵥ')

/-- For each of the two sides a single choice of models with cofinal
rows suffices for all choices of the irreducible realizations. -/
def FamilyHeckeStatement : Prop :=
  FamilyHeckeLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{v,r,0})
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (e : J.simple)
    (t₀ : ℝ) (c₀ : Z.U.CA Z.D) (U₀ : Finset J.simple) (cov : Covers J t₀ c₀ U₀)
    (res : J.Resolutions) (he : Function.Surjective (J.system.member e.val))
    {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}
    (X : ComponentForms ψ (B.Y e.val).D (J.σ e.val) p) (Q : CriticalPlace.{v,r,t,l,k,y} X q),
    B.Admissible → B.SymmetricTransfer J.σ → res.SpectralBounds t₀ c₀ →
    let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
    FamilySystem.AtPlace.Inducing.{w,i,0,0,0,0,t,l,k,y,y₁,t₁,g} Y →
    FamilyTraces.ProbesAt.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} hs ha J e t₀ c₀ U₀ cov he X Q

end Langlands.Stabilization.StandardModel
