import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport

/-! # Comparison of the weighted Iwasawa norms under rational transport -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

/-- Images of the parabolic subgroups and equality of the extended restriction norms
on normalized continuous sections, for independent cutoffs and a common compact. -/
def InducedTransportNormStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X Y : InducingParabolic D M)
    (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G), X.Transport Y τ →
    parabolicUnipotentImage F Y.p Y.iU =
      (parabolicUnipotentImage F X.p X.iU).map τ.toMonoidHom ∧
    parabolicQuotientSubgroup F Y.p Y.iU Y.l =
      (parabolicQuotientSubgroup F X.p X.iU X.l).map τ.toMonoidHom ∧
    ∀ v : AdelicGroupPoints F G → ℂ, Continuous v →
      IsLeftInvariantUnder F G (parabolicQuotientSubgroup F X.p X.iU X.l) v →
      IsSplitComponentEquivariant X.p X.l v →
      IsSplitComponentEquivariant Y.p Y.l (v ∘ τ.symm) ∧
      eLpNorm (inducedRestriction D.K Y.p Y.l (v ∘ τ.symm)) 2 Y.measure =
        eLpNorm (inducedRestriction D.K X.p X.l v) 2 X.measure

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
