import Langlands.TraceFormula.TwistedDiscrete.ImaginaryTransfer
import Langlands.TraceFormula.TwistedDiscrete.InducedCasimir
import Langlands.TraceFormula.TwistedDiscrete.EllipticLevelTest
import Langlands.TraceFormula.TwistedDiscrete.OrthogonalBlockGraph

/-! # Conjugation of the elliptic action through the unitary transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y : InducingParabolic D M}
  {τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}

/-- Invariance under the transporting Weyl element on the common Levi, and
triviality of the imaginary parameter on the positive split centre of `G`. -/
def InducingParabolic.Transport.FixedParameter (t : X.Transport Y τ)
    (ν : RealCharacterParameter F X.P) : Prop :=
  realWeylParameter X.l t.levi.inv Y.π ν = realWeylParameter X.l (𝟙 M) Y.π ν ∧
  ∀ z ∈ canonicalSubgroup F G, X.hK.heightPower (imaginaryParameter F X.P ν) z = 1

/-- In the chart of the twisted component, left translation sends `x` to `τ(x) a`
where `τ = Ad(a) θ`. -/
def twistedTranslate (hG : IsConnectedReductive G) (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    (a : normOneSubgroup F G) (f : normOneSubgroup F G → ℂ) (x : normOneSubgroup F G) : ℂ :=
  f (canonicalNormOneProjection hG (τ x.val) * a)

/-- The tested factor after the two unitary operators, with the order of (9.1). -/
def testedTransfer (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space)
    (S : RealCharacterParameter F X.P → X.Space ≃ₗᵢ[ℂ] Y.Space) (Z : Y.Space ≃ₗᵢ[ℂ] X.Space)
    (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G) (a : normOneSubgroup F G)
    (f : normOneSubgroup F G → ℂ) (ν : RealCharacterParameter F X.P) : X.Space →L[ℂ] X.Space :=
  ((S ν).trans Z : X.Space →L[ℂ] X.Space).comp
    (levelOperator (ρ ν) (twistedTranslate D.hG τ a f))

/-- Differential conjugation on the transported smooth rows and the closed graph
identity for all powers on the images of tested operators. -/
def TransportedEllipticTestStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {X Y : InducingParabolic D M}
    {τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} (t : X.Transport Y τ)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space)
    (σ : RealCharacterParameter F Y.P → Representation ℂ (AdelicGroupPoints F G) Y.Space),
    IsImaginaryInducedAction X ρ → IsImaginaryInducedAction Y σ →
    ∀ S, t.IsImaginaryTransfer ρ σ S → ∀ Z : Y.Space ≃ₗᵢ[ℂ] X.Space,
    Y.IsStandardAtZero X (Z : Y.Space →L[ℂ] X.Space) →
    ∀ (K : OpenSubgroup (FiniteAdelicGroupPoints F G)), IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    finiteLevel K ≤ D.K →
    ∀ (C : X.CasimirFrame) (πValue τValue : X.OccurringType (ρ 0) K → ℝ),
    X.HasBlockCasimir ρ K C πValue τValue →
    ∀ (a : normOneSubgroup F G) (f : normOneSubgroup F G → ℂ), LevelTest D.hsmooth D.hG K.toSubgroup f →
    let R := testedTransfer (X := X) (Y := Y) ρ S Z τ a
    let L := twistedTranslate D.hG τ a f
    Integrable L Measure.haar ∧
    (∀ v, Continuous fun x : Fin X.n → ℝ => R f (X.e x) v) ∧
    (∀ ν v, R f ν v = Z (∫ x : normOneSubgroup F G, L x • S ν (ρ ν x.val v) ∂Measure.haar)) ∧
    (∀ ν v, fixedProjection (ρ ν) ((finiteLevel K).comap τ.toMonoidHom) (levelOperator (ρ ν) L v) =
      levelOperator (ρ ν) L v) ∧
    ∀ ν, t.FixedParameter ν →
    let U := (S ν).trans Z
    let eig := fun j => C.mu πValue τValue j ν
    (∀ g, ρ ν (normOneEnd D.hG g) = ρ ν g) ∧
    (∀ j, ∀ y ∈ X.levelBlock (ρ 0) K j,
      SmoothEigenrow D.hsmooth (normOneTangent D.hsmooth D.hG ∘ C.Y)
        ((ρ ν).comp τ.symm.toMonoidHom) (U.symm y) (eig j : ℂ)) ∧
    ∀ r : ℕ, let h := (levelDelta D.hsmooth D.hG C.Y)^[r] f
      ‖R h ν‖ ≤ levelDeltaNorm D.hsmooth D.hG C.Y r f ∧
      ∀ v, (R f ν v, R h ν v) ∈ closedBlockGraph (X.levelBlock (ρ 0) K)
        (blockPower (X.levelBlock (ρ 0) K) eig r)


end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
