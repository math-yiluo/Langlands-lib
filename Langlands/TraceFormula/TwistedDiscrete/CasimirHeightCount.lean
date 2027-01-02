import Langlands.TraceFormula.TwistedDiscrete.InducedCasimir
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass

/-! # Multiplicity count at the two Casimir eigenvalues -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

/-- Transfer counting at the projected elliptic eigenvalue to the height used in
one-dimensional intertwining bounds, retaining every copy in each level block. -/
def CasimirHeightCountStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space),
    IsImaginaryInducedAction X ρ →
    CanonicalDiscreteTraceClass X.r.isCompatible.levi.isConnectedReductive →
    ∀ (K : OpenSubgroup (FiniteAdelicGroupPoints F G)), IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    finiteLevel K ≤ D.K →
    ∀ (C : X.CasimirFrame) (πValue τValue : X.OccurringType (ρ 0) K → ℝ),
    X.HasBlockCasimir ρ K C πValue τValue →
    let d := X.levelDimension (ρ 0) K
    let H := casimirHeight πValue τValue
    (∀ j, 1 ≤ d j) ∧ ∃ (c : ℝ) (b : ℕ), SpectralCounting H d c b ∧
      ∀ a : ℕ, b < a → Summable (fun j => d j / H j ^ a)


end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
