import Langlands.Stabilization.Spectral.AdelicStableDiscrete
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Coefficient.Ordinary
import Langlands.Stabilization.Conventions.TrivialTwistSpectralStatement

/-! # The ordinary specialization of spectral stabilization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Theorem

open Langlands.Global GroupScheme TraceFormula TraceFormula.TwistedDiscrete
  Langlands.Global.RestrictionSplitCentre TraceFormula.L2Factorization
  Endoscopy.Generic Coefficient

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}

/-- The ordinary trace on the full space of the representation. -/
def ordinaryCharacter (π : AdelicOmegaRep.{0,v} D) (f : D.Test) : ℂ :=
  FiniteRankEnd.trace (V := π.V) ⟨(π.integrated f).toLinearMap, (π.integrals f).choose_spec.1⟩

/-- MW's summation order, with the ordinary integrated characters. -/
def ordinaryTrace (S : AdelicSpectrum.{v,w} D K ram I) (d : I → ℂ) (f : D.Test) : ℂ :=
  ∑' ν, ∑' i, S.infinitesimalPart d ν i * ordinaryCharacter (S.rep i) f

/-- Endoscopic distribution with the ordinary relative Tamagawa coefficient. -/
def ordinaryDistribution (E : AdelicEndoscopicFamily.{v,w,v',w',u} S) (f : D.Test) : ℂ :=
  ∑' j, (kottwitzCoefficient (E.globalData j) : ℂ) *
    (E.source j).tests.transfer (E.source j).stable f

/-- With identity chart and normalized extensions, X.8.1(1) is precisely
the ordinary distribution identity. -/
def OrdinaryStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (E : AdelicEndoscopicFamily.{v,w,v',w',u} S),
    D.theta = 1 → D.omega = 1 →
    (∀ i, (S.rep i).twist = ContinuousLinearEquiv.refl ℂ _) →
    (∃ L : MatrixLGroup E.W, E.L = L.untwisted) → E.a = 1 →
    E.L.toMatrixLGroup.IsReductiveModel → (∀ j, HasDiagonalCartan (E.datum j).datum.dual) →
    (∀ i f, (S.rep i).character f = ordinaryCharacter (S.rep i) f) ∧
    (∀ j, E.weight j = (arthurCoefficient (E.globalData j) : ℂ) ∧
      E.weight j = (kottwitzCoefficient (E.globalData j) : ℂ)) ∧
    (∀ d, S.trace d = E.distribution ↔ ordinaryTrace S d = ordinaryDistribution E) ∧
    ∀ P : AdelicDiscreteModel D, P.B.U = LinearIsometryEquiv.refl ℂ _ →
      P.B.θa = 1 ∧ P.B.ξ = 1 ∧ centralDeterminant P.B.θa = 1 ∧
      P.B.action = canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG

end Langlands.Stabilization.Spectral.Theorem

#check Langlands.Stabilization.Spectral.Theorem.OrdinaryStatement
