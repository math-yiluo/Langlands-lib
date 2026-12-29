import Langlands.Stabilization.TwistedElliptic.TorusResolution
import Langlands.GroupScheme.EndomorphismFixedSubgroup

/-! # Fixed subgroups in the preimage of a preserved maximal torus -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The fixed subgroup in the simply connected covering torus is split
when the ambient automorphism preserves a Borel pair. -/
def FixedCoverTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [IsAlgClosed F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {G D C A H B : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D}, IsSimplyConnectedDerivedCover d π →
    ∀ (α : G ≅ G) {b : B ⟶ G} {t : T.toGrp ⟶ G}, IsBorelPair b t →
      SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b →
      SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t →
      ∀ a : A ⟶ C, IsClosedSubgroup a →
        SubgroupFunctor.range a = (SubgroupFunctor.range t).comap (π ≫ d) →
        ∀ u : A ≅ A, u.hom ≫ a ≫ π ≫ d = a ≫ π ≫ d ≫ α.hom →
          ∀ k : H ⟶ A, IsClosedSubgroup k →
            SubgroupFunctor.range k = endomorphismFixedSubgroup u.hom → IsSplitTorus H

end Langlands.Stabilization.TwistedElliptic
