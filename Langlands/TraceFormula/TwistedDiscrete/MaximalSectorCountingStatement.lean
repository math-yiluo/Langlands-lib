import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceSector

/-! # Polynomial counting for sectors with vanishing lower constant terms -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.ArthurTruncation

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

/-- A single adapted frame works for all covered sectors at all levels in
the chosen compact. The Levi condition is automatic in rank at most two. -/
def MaximalSectorCountingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : InductionData F G), IsMaximalFaceCompact hi hν D →
    let fam := StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν
    ((simpleRelativeRoots i ν).ncard ≤ 2 ∨
      ∀ S : ↥(maximalCutoffFaces ν D.hG hi), CanonicalDiscreteTraceClass
        (fam.isCompatible (maximalFaceIndex D.hG hi S)).levi.isConnectedReductive) →
    ∃ (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
      AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J ∧
        HasMaximalSectorCount D hi ν X

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
