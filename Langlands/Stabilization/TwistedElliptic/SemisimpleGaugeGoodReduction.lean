import Langlands.Stabilization.TwistedElliptic.TamagawaTraceTests
import Langlands.GroupScheme.Lie.DimensionInduction

/-! # Point-count description of the good factors of a rational gauge -/

open AlgebraicGeometry Filter

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TraceDensity

universe u

/-- At almost every finite place the relative gauge mass is a normalized
point count of a semisimple group of the same dimension. -/
def SemisimpleGaugeGoodReductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d), IsSemisimple A →
      ∀ᶠ v : FinitePlace F in cofinite,
        ∃ (k : Type u) (_ : Field k) (_ : Finite k) (G : GroupScheme (Spec (CommRingCat.of k)))
          (_ : IsAffineHom G.X.hom), IsSemisimple G ∧ Lie.dimension G = d ∧
            Nat.card k = Ideal.absNorm v.asIdeal ∧
            a.localFactor (.inr v) = (Nat.card (rationalPoints G) : ℝ) / (Nat.card k : ℝ) ^ d

end Langlands.Stabilization.TwistedElliptic
