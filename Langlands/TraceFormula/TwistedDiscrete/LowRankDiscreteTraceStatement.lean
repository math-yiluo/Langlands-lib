import Langlands.TraceFormula.TwistedDiscrete.LowRankProperLevi

/-! # Low-rank discrete trace estimates over number fields -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

/-- The canonical discrete trace estimate and counting in relative semisimple
rank at most one, and the corresponding trace estimate on all proper inducing
groups in ambient relative semisimple rank at most two. -/
def LowRankDiscreteTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (fam : StandardParabolicFamily F G),
    ((simpleRelativeRoots fam.i fam.ν).ncard ≤ 1 →
      CanonicalDiscreteTraceClass fam.connectedReductive ∧
      ∀ {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom),
        Nonempty (CountedDiscreteSpectrum hs
          (canonicalL2RightAction F G centralSplitTorusCharacter fam.connectedReductive))) ∧
    ((simpleRelativeRoots fam.i fam.ν).ncard ≤ 2 → ProperLeviTraceClass F G)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
