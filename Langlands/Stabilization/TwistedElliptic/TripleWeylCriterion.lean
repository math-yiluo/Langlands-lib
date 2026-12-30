import Langlands.Stabilization.TwistedElliptic.EndoscopicIndexReduction

/-! # Reduction of the admissible-triple comparison to a normalizer criterion -/

namespace Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

universe u

/-- The stable centralizer criterion for individual normalizers suffices for
the root and Galois comparisons of admissible triples. -/
def WeylComparisonReductionStatement : Prop :=
  CentralWeylCriterionStatement.{u} → WeylComparisonStatement.{u}

end Langlands.Stabilization.TwistedElliptic.AdmissibleTriple
