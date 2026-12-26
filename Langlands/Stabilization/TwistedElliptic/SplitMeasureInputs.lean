import Langlands.Stabilization.TwistedElliptic.SplitMeasure

/-! # Character lattices of stable centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- The rational characters of the stable centralizer of a quasi-semisimple
point form a finitely generated group, and restriction to any split component
has torsion kernel and finite-index image. -/
def StableSplitComponentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    Module.Finite ℤ (rationalCharacters (stable hG θ p)) ∧
    ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ stable hG θ p),
      IsSplitComponent a →
        (characterRestrict a).ker ≤ AddCommGroup.torsion (rationalCharacters (stable hG θ p)) ∧
        (characterRestrict a).range.FiniteIndex

/-- Sufficient character hypotheses for the independence of measures in
Labesse (2004), Lemma V.1.1. For every automorphism, require finite-index
restriction at each elliptic point and an integral isomorphism of the two
stable centralizers' rational character groups respecting all restrictions
from the ambient group for each pair of elliptic points. -/
def EllipticCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    (∀ p : rationalPoints G, IsElliptic hG θ p →
      (characterRestrict (stableι hG θ p)).range.FiniteIndex) ∧
    ∀ p q : rationalPoints G, IsElliptic hG θ p → IsElliptic hG θ q →
      ∃ φ : rationalCharacters (stable hG θ p) ≃+ rationalCharacters (stable hG θ q),
        ∀ χ : rationalCharacters G,
          φ (characterRestrict (stableι hG θ p) χ) = characterRestrict (stableι hG θ q) χ

end Langlands.Stabilization.TwistedElliptic
