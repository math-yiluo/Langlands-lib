import Langlands.Global.AdelicSpectralTransformSpaces
import Mathlib.RepresentationTheory.Basic

/-! # Discrete induction for several parabolics of the same Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Global Langlands.Global.AdelicGroupPoints

/-- Common data for discrete induction in the normalized function model. -/
structure InductionData (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] where
  hG : IsConnectedReductive G
  K : Subgroup (AdelicGroupPoints F G)
  hmax : IsMaximalCompactSubgroup F G K
  N : ℕ
  rho : MatrixRepresentation G (Fin N)
  hrho : IsClosedSubgroup rho
  d : ℕ
  hsmooth : SmoothOfRelativeDimension d G.X.hom
  hcalc : AdelicDifferentialCommutator F G hsmooth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A presented parabolic with Levi `M`, its Iwasawa measure, chart and cutoff.
The embedding of `M` in `G` is `l ≫ p`. -/
structure InducingParabolic (D : InductionData F G)
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  A : CommGroupScheme (Spec (CommRingCat.of F))
  [affineP : IsAffine P.X.left]
  [affineU : IsAffine U.X.left]
  p : P ⟶ G
  [closedP : IsClosedImmersion p.hom.hom.left]
  iU : U ⟶ P
  [closedU : IsClosedImmersion (iU ≫ p).hom.hom.left]
  l : M ⟶ P
  π : P ⟶ M
  hπ : l ≫ π = 𝟙 M
  hUR : LeviSubgroup.IsGeometricUnipotentRadical iU
  hMul : IsIso (subgroupMultiplication l iU)
  a : A.toGrp ⟶ M
  r : ParabolicRootPresentation p l a
  [monoI : Mono r.data.i.hom.hom.left]
  [finiteW : Fintype (relativeWeylGroup r.data.i)]
  [monoF : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  hA : IsSplitTorus A.toGrp
  hT : IsSplitTorus r.data.T.toGrp
  hK : IsIwasawaCompact p D.K
  μM : Measure (AdelicGroupPoints F M)
  [haar : μM.IsHaarMeasure]
  hμM :
    haveI := IsClosedSubgroup.locallyOfFiniteType (j := p) closedP
    IsIwasawaCompatibleMeasure D.K hK.isCompact p iU l μM
  n : ℕ
  e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P
  β : (Fin n → ℝ) → ℝ
  hβ : Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1

namespace InducingParabolic

attribute [instance] affineP affineU closedP closedU monoI finiteW monoF haar

variable {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

instance finiteTypeP : LocallyOfFiniteType X.P.X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (j := X.p) X.closedP

/-- The weighted restriction measure on the compact group times the rational Levi quotient. -/
abbrev measure := inducedL2Measure D.K X.hK.isCompact X.l X.μM X.e X.β

/-- The completed discrete induced space. -/
abbrev Space : Type :=
  inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc X.p X.iU X.l X.μM X.e X.β

instance completeSpace : CompleteSpace X.Space :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Square integrability modulo the split component, including residual data. -/
abbrev IsForm (v : AdelicGroupPoints F G → ℂ) : Prop :=
  IsSquareIntegrableInducedForm D.K X.hK.isCompact D.rho D.hsmooth D.hcalc X.p X.iU X.l v

/-- The restriction of `v` represents the class `h`. -/
def Represents (h : X.Space) (v : AdelicGroupPoints F G → ℂ) : Prop :=
  ⇑(h : Lp ℂ 2 X.measure) =ᵐ[X.measure] inducedRestriction D.K X.p X.l v

/-- Strongly continuous right translation at parameter zero. The half modulus is
already included in the inducing functions. A translate need not be compact finite. -/
structure IsRightAction (ρ : Representation ℂ (AdelicGroupPoints F G) X.Space) : Prop where
  norm : ∀ y h, ‖ρ y h‖ = ‖h‖
  continuous : ∀ h, Continuous (fun y => ρ y h)
  translate : ∀ {v h}, X.IsForm v → X.Represents h v → ∀ y,
    X.Represents (ρ y h) (fun g => v (g * y))

end InducingParabolic

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
