import Langlands.Stabilization.StandardModel.FamilyComparison
import Langlands.Stabilization.StandardModel.CompanionRealization
import Langlands.Stabilization.StandardModel.CompanionDecomposition

/-! # Supplementary comparison on a given unitary companion representation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
open Endoscopy.Tempered.WeakGlobalization Coefficient Global.HeckeData ParameterImage
open FamilyTraces Langlands.Analysis

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g b z h

set_option maxHeartbeats 1400000 in
/-- One place expansion for the original family and all the enlarged families.
The supplementary identity on an enlarged side forces the given involution
on the companion Hilbert space to be the identity. -/
def FamilyRealizationStatement : Prop :=
  FamilyComparisonStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g,b,z,h} →
  CompanionRealizationStatement.{0} → CompanionDecompositionStatement.{0,i} →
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
      (∀ A, H.spectral.lhs A = ∑' j, J.traced t₀ c₀ j A) ∧
      Vanishes J e t₀ c₀ Q H.spectral.lhs True ∧
      ∀ (j : J.simple) {𝓗 : Type} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
        (π : AdelicGroupPoints F (B.Y j.val).G →* (𝓗 →L[ℂ] 𝓗)) (R₀ : 𝓗 →L[ℂ] 𝓗)
        (hR : ∀ x, R₀ (R₀ x) = x) (hc : ∀ g, Commute R₀ (π g)),
        Langlands.Archimedean.IsContinuousRepresentation π →
        (∀ g x y, Inner.inner ℂ (π g x) (π g y) = Inner.inner ℂ x y) →
        (∀ L : OpenSubgroup (FiniteAdelicGroupPoints F (B.Y j.val).G), L ≤ (B.Y j.val).D.Kf →
          Langlands.Archimedean.IsAdmissible (CompanionRealization.level π L) (B.Y j.val).D.K) →
        ∃ C : CompanionRealization (B.Y j.val).D (J.σ j.val) (J.volume j.val) π,
        let Uᵥ := C.companion R₀ hR hc
        ∀ {Wᵥ : Type v} [Group Wᵥ] {Lᵥ : MatrixLGroup Wᵥ} {Rᵥ : Type r} [Group Rᵥ]
          {ψᵥ : ParameterImage Lᵥ Rᵥ} {pᵥ : FinitePlace F}
          (Xᵥ : ComponentForms ψᵥ (B.Y j.val).D (J.σ j.val) pᵥ),
          (∀ f g, Uᵥ.levi ((B.Y j.val).D.prodAt (J.σ j.val) (.inr pᵥ) Xᵥ.split f g) =
            Xᵥ.endoHere 1 f * Xᵥ.endoAway 1 g) →
          (∀ f g, Uᵥ.twisted ((B.Y j.val).D.prodAt (J.σ j.val) (.inr pᵥ) Xᵥ.split f g) =
            Xᵥ.opHere 1 f * Xᵥ.opAway 1 g) →
          let side := H.spectralWith (DoubledFamilies.extra H (Xᵥ.terms hs ha)
            (J.system.member j.val) Uᵥ.levi)
          Function.Surjective (J.system.member j.val) ∧
          (∀ f, Xᵥ.endo hs 1 f = Uᵥ.levi f ∧ Xᵥ.op hs 1 f = Uᵥ.twisted f) ∧
          FamilyPlace.Ready side (Q.expansion hs ha ε) ∧
          (∀ A, side.lhs A = (∑' j, J.traced t₀ c₀ j A) + (1 / 8 : ℂ) *
            (Uᵥ.levi (J.system.member j.val A) - Uᵥ.twisted (J.system.member j.val A))) ∧
          Vanishes J e t₀ c₀ Q side.lhs (Uᵥ.negative = ⊥ ∧ R₀ = 1 ∧
            ∀ f, Xᵥ.endo hs 1 f = Xᵥ.op hs 1 f)

end Langlands.Stabilization.StandardModel
