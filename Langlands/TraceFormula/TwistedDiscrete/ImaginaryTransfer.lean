import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferStatement
import Langlands.TraceFormula.TwistedDiscrete.InducedLevelBlocks

/-! # Imaginary transfer and the two level projections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

/-- Orthogonal projection onto the closure of the fixed space. For an isometric
action the fixed space is already closed. -/
def fixedProjection {A H : Type*} [Group A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation ℂ A H) (K : Subgroup A) : H →L[ℂ] H :=
  let B := (fixedIn ρ ⊤ (K : Set A)).topologicalClosure
  letI : CompleteSpace B := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  B.subtypeL.comp B.orthogonalProjectionOnto

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y : InducingParabolic D M}
  {τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}

/-- Section formula of §9, with `τ` the adjoint action of the twisted representative. -/
def Transport.imaginarySection (t : X.Transport Y τ) (ν : RealCharacterParameter F X.P)
    (φ : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G) : ℂ :=
  X.hK.parameterTwist φ (imaginaryParameter F X.P ν) (τ.symm g) /
    Y.hK.heightPower (imaginaryParameter F Y.P (realWeylParameter X.l t.levi.inv Y.π ν)) g

/-- A unitary realization of the parameter-dependent transfer on the completion. -/
def Transport.IsImaginaryTransfer (t : X.Transport Y τ)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space)
    (σ : RealCharacterParameter F Y.P → Representation ℂ (AdelicGroupPoints F G) Y.Space)
    (S : RealCharacterParameter F X.P → X.Space ≃ₗᵢ[ℂ] Y.Space) : Prop :=
  (∀ ν φ h, X.IsForm φ → X.Represents h φ → Y.Represents (S ν h) (t.imaginarySection ν φ)) ∧
  (∀ ν, IsTwistedTransfer (ρ ν) (σ (realWeylParameter X.l t.levi.inv Y.π ν)) τ 1 (S ν)) ∧
  ∀ h : X.Space, Continuous (fun x : Fin X.n → ℝ => S (X.e x) h)

end InducingParabolic

/-- Realize the imaginary transfer. After the standard operator at zero, the
transported projection identity holds without requiring the conjugated level
to be contained in the original maximal compact. -/
def ImaginaryTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} {X Y : InducingParabolic D M}
    {τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} (t : X.Transport Y τ)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space)
    (σ : RealCharacterParameter F Y.P → Representation ℂ (AdelicGroupPoints F G) Y.Space),
    IsImaginaryInducedAction X ρ → IsImaginaryInducedAction Y σ →
    (∃! S, t.IsImaginaryTransfer ρ σ S) ∧
    ∀ S, t.IsImaginaryTransfer ρ σ S → ∀ Z : Y.Space ≃ₗᵢ[ℂ] X.Space,
    Y.IsStandardAtZero X (Z : Y.Space →L[ℂ] X.Space) →
    ∀ (K : OpenSubgroup (FiniteAdelicGroupPoints F G)), IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    finiteLevel K ≤ D.K → ∀ ν,
    let U := (S ν).trans Z
    let Kw := (finiteLevel K).comap τ.toMonoidHom
    (∀ g ∈ Kw, ∀ v, U (ρ ν g v) = ρ ν (τ g) (U v)) ∧
    ∀ v, U (fixedProjection (ρ ν) Kw v) = fixedProjection (ρ ν) (finiteLevel K) (U v)


end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
