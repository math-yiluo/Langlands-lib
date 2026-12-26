import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # Descent of the stable centralizer of a semi-special point

Labesse, *Stable twisted trace formula: elliptic terms*, Lemma III.4.2, p. 503,
the implication from semi-special to defined over the ground field.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Labesse III.4.2, one implication: the geometric stable centralizer of a
semi-special point `q θ*` of a quasi-split twisted chart over a number field has
a closed smooth model over the ground field. -/
def SemiSpecialDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F) (q : Geom L.group),
    L.SemiSpecial q → Nonempty (StableModel L q)

end Langlands.Stabilization.TwistedElliptic
