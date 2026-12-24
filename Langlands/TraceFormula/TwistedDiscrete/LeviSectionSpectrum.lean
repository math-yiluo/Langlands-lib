import Langlands.TraceFormula.TwistedDiscrete.InducedLeviSection
import Langlands.Global.AdelicParabolicSpectrum

/-! # Discrete spectral support of the normalized Levi section -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-- Each section of a square-integrable inducing form at a compact argument belongs
 to the discrete spectrum of the Levi on the canonical quotient. -/
def LeviSectionSpectrumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    {φ : AdelicGroupPoints F G → ℂ} (hφ : X.IsForm φ) (k : D.K),
    X.leviSection hφ k ∈ discreteSpectrum F M X.r.isCompatible.levi.isConnectedReductive

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
