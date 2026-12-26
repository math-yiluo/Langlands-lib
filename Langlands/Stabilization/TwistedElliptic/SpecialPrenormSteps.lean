import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm

/-! # The steps of Labesse's special prenorm theorem

Labesse derives Theorem III.4.9 from Proposition III.3.4, Lemma III.4.4,
Proposition III.4.8 and the descent and inner-form assertions for special
pairs. This module states these inputs for the quasi-split charts and
`L`-pairs of `Prenorm`, and the implication that assembles them into
`SpecialPrenormStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- The position of `I_q` inside `J_q` used in Labesse II.1.5, II.2.1 and
the proof of III.4.4, for a quasi-semisimple point `q θ*`. The group `I_q`
lies in `J_q` and fixes `q`. An element of `J_q` centralizing `I_q` is
central in `J_q`. A central element of `J_q` fixing `q` lies in `I_q`. -/
def SpecialCentreStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F) (q : Geom L.group),
    Nonempty (L.PreservedPair q) →
      L.I q ≤ L.J q ∧
      (∀ t ∈ L.I q, (geomChart L.twist).conj t q = q) ∧
      (∀ b ∈ L.J q, (∀ t ∈ L.I q, b * t = t * b) → b ∈ L.centerJ q) ∧
      ∀ b ∈ L.centerJ q, (geomChart L.twist).conj b q = q → b ∈ L.I q

/-- Labesse III.3.4: every rational quasi-semisimple point has a prenorm. -/
def PrenormExistenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∃ A : LPair D, A.IsPrenorm p

/-- Labesse III.4.8: every `L`-pair is conjugate to a special pair whose
stable centralizer descends with quasi-split identity component. -/
def QuasiSplitSpecialPairStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (A : LPair D),
    ∃ B : LPair D, A.Conjugate B ∧ B.Special ∧ L.QuasiSplitI B.point

/-- The inner-form assertion of Labesse III.4.9 for special prenorms: the
stable centralizer of a special pair that is a prenorm for `p θ` has a closed
model over `F`, and for every transporter `x` of the prenorm the isomorphism
`Int(x) ψ` identifies the stable centralizer of `p θ` with it, with inner
Galois discrepancy. -/
def SpecialInnerStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (p : rationalPoints G) (A : LPair D),
    A.Special → A.IsPrenorm p →
      L.DescendsI A.point ∧
      ∀ x : Geom L.group, D.translate x (geometricPoint p) = A.point →
        D.translatedCochain x = A.a → D.IdentifiesInner hG p A.point x

/-- The four steps above imply Labesse III.4.9 together with the uniqueness
assertion of III.4.4, as in Labesse's proof on p. 509. -/
def SpecialPrenormReductionStatement : Prop :=
  SpecialCentreStatement.{u} → PrenormExistenceStatement.{u} →
    QuasiSplitSpecialPairStatement.{u} → SpecialInnerStatement.{u} →
      SpecialPrenormStatement.{u}

end Langlands.Stabilization.TwistedElliptic
