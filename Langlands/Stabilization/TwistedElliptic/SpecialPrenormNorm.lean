import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm

/-! # A necessary norm condition for special prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

universe u v

/-- For an involution `σ`, a special prenorm forces `u(σ) σ(u(σ))` into
the image of any subgroup containing the stable subgroup and the products
`σ(z) z` for all `z` centralizing it. -/
def SpecialPrenormNormStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (p : rationalPoints G) (σ : Gal F), σ * σ = 1 →
    ∀ K : Subgroup (Geom G), geomStable hG θ p ≤ K →
    (∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → (σ • z) * z ∈ K) →
    ∀ q : Geom L.group, D.SpecialPrenorm p q →
    (geomIso D.groupIso).symm (D.u σ * (σ • D.u σ)) ∈ K

/-- Degree-four matrix data that violate the norm condition. This implication
does not assert that a twisted inner form realizing the data exists. -/
def SpecialPrenormUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) (p : rationalPoints G) (σ : Gal F), σ * σ = 1 →
    ∀ {k : Type v} [Field k] [CharZero k] [IsAlgClosed k]
      (ρ : Geom G →* Matrix (Fin 4) (Fin 4) k) (bar : k →+* k) (a : k),
    let P := diagonal ![(1 : k), 1, 1, -1]
    a ^ 4 = -1 → bar a * a = 1 →
    (∀ t, (ρ t).det = 1) →
    (∀ X : Matrix (Fin 4) (Fin 4) k, X.det = 1 → ∃ t, ρ t = X) →
    (∀ t, ρ (σ • t) * P * ((ρ t).map bar)ᵀ = P) →
    ρ ((geomIso D.groupIso).symm (D.u σ)) =
      !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0] →
    (∀ t, t ∈ geomFull hG θ p ↔ ρ t * P * (ρ t)ᵀ = P) →
    ∀ q : Geom L.group, ¬ D.SpecialPrenorm p q

/-- The norm condition and its application to the degree-four unitary data. -/
def SpecialPrenormObstructionStatement : Prop :=
  SpecialPrenormNormStatement.{u} ∧ SpecialPrenormUnitaryStatement.{u,v}

end Langlands.Stabilization.TwistedElliptic
