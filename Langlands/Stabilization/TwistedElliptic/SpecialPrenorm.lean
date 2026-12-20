import Langlands.Stabilization.TwistedElliptic.RegularPrenorm

/-! # Labesse's special prenorm theorem

The stable relation on special points uses equivalence of their special
pairs, with no rationality assumption on the points in the quasi-split chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- Special points for the chosen inner form, as in III.4.3. -/
def IsSpecialPoint (q : Geom L.group) : Prop :=
  ∃ A : LPair D, A.point = q ∧ A.Special

/-- Stable conjugacy of special points via III.3.5 and III.4.4. -/
def StablyConjugateSpecial (q r : Geom L.group) : Prop :=
  ∃ A B : LPair D, A.point = q ∧ B.point = r ∧ A.Special ∧ B.Special ∧ A.Equivalent B

/-- Stable conjugacy of a pair of special prenorms of the given rational points. -/
def HaveEquivalentSpecialPrenorms (p s : rationalPoints G) : Prop :=
  ∃ q r : Geom L.group,
    D.SpecialPrenorm p q ∧ D.SpecialPrenorm s r ∧ D.StablyConjugateSpecial q r

end TwistedInnerForm

/-- Labesse III.4.9, including singular quasi-semisimple elements, with the
independence of the special pair from III.4.4. -/
def SpecialPrenormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L),
    (∀ A B : LPair D, A.Special → B.Special → A.point = B.point → A.Equivalent B) ∧
    ∀ p : rationalPoints G, IsQuasiSemisimple θ p →
      D.SpecialPrenormConclusion hG p ∧
      ∀ s : rationalPoints G, IsQuasiSemisimple θ s →
        (StablyConjugate hG θ p s ↔ D.HaveEquivalentSpecialPrenorms p s)

end Langlands.Stabilization.TwistedElliptic
