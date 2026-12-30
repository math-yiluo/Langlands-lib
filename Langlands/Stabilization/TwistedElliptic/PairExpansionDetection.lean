import Langlands.Stabilization.TwistedElliptic.PairExpansionCriterion

/-! # Detection of rational elliptic classes in the pair expansion -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- Existence of special prenorms on the rational elliptic locus of the expansion. -/
def PairExpansion.EllipticPrenorms : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
      ∀ p : EllipticPoint hG θ, ∃ q, D.SpecialPrenorm p.val q

/-- Positive rational orbital integrals detect every omitted elliptic class. -/
def PairExpansionDetectionStatement : Prop :=
  RationalExpansionStatement.{u} → HomogeneousMeasureStatement.{u} →
    EllipticIndexStatement.{u} → OrbitalSignStatement.{u} → OrbitalPoissonStatement.{u} →
      (PairExpansion.OmittedBlocksVanish.{u} ↔ PairExpansion.EllipticPrenorms.{u}) ∧
      (SpecialPairsStatement.{u} → SpecialMeasureStatement.{u} →
        SpecialComparisonStatement.{u} → SpecialFinitenessStatement.{u} →
          (PairExpansionStatement.{u} ↔ PairExpansion.EllipticPrenorms.{u}))

end Langlands.Stabilization.TwistedElliptic
