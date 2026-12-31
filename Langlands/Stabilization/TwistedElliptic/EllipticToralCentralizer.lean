import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Rational cocharacters of a toral centralizer in an elliptic stable model -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Choose a maximal torus on the simply connected derived cover of `I°` so that
every rational cocharacter of its centralizer in `I` is central in the ambient group. -/
def EllipticToralCentralizerStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (M : StableModel L q) {D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ identityComponent M.I} {π : C ⟶ D},
    IsSimplyConnectedDerivedCover d π → M.Elliptic →
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ C),
      IsMaximalTorus s ∧ ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ L.group,
        SubgroupFunctor.range χ ≤ toralCentralizer M.i (s ≫ π ≫ d ≫ identityComponentι M.I) →
          IsCentral χ

end Langlands.Stabilization.TwistedElliptic
