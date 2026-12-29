import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # An ambient torus belonging to a preserved Borel pair -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- A torus mapping into the neutral stable centralizer is contained in an
ambient rational maximal torus of a geometrically preserved Borel pair. -/
def PreservedAmbientTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (M : StableModel L q), Nonempty (L.PreservedPair q) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (a : S.toGrp ⟶ identityComponent M.I),
      IsTorus S.toGrp →
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
        IsMaximalTorus t ∧ (∃ f : S.toGrp ⟶ T.toGrp, f ≫ t = a ≫ identityComponentι M.I ≫ M.i) ∧
        ∃ P : L.PreservedPair q,
          SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map t) =
            SubgroupFunctor.range P.t

end Langlands.Stabilization.TwistedElliptic
