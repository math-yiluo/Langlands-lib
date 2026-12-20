import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.Endoscopy.TwistedConjugacy
import Langlands.GroupScheme.GaloisPointRational
import Mathlib.FieldTheory.KrullTopology

/-! # Stable conjugacy in a rational chart

Labesse, §III.1. The transporter convention is right conjugation, with
boundary `x σ(x)⁻¹`. The subgroup imposing the descent condition is the
stable centralizer.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The absolute Galois group in characteristic zero, with the Krull topology. -/
abbrev Gal (F : Type u) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

/-- Geometric points in the coefficient convention of `GaloisPoint`. -/
abbrev Geom (G : GroupScheme (Spec (CommRingCat.of F))) :=
  G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))

/-- Extension of a rational point to the algebraic closure. -/
def geometricPoint (p : rationalPoints G) : Geom G :=
  GaloisPoint.extend F (AlgebraicClosure F) G (GaloisPointComparison.rationalCoeffEquiv F G p)

/-- The endpoint of the transporter `x` starting at `p θ`, in the chart. -/
def endpoint (θ : G ≅ G) (p : rationalPoints G) (x : Geom G) : Geom G :=
  x⁻¹ * geometricPoint p * G.affinePointsTarget θ.hom _ x

variable [CharZero F]

namespace Centralizer

/-- The stable subgroup inside the ambient geometric points. -/
def geomStable (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) :
    Subgroup (Geom G) :=
  ((stable hG θ p).affinePointsTarget (stableι hG θ p) (CommAlgCat.of F (AlgebraicClosure F))).range

/-- The full subgroup inside the ambient geometric points. -/
def geomFull (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) :
    Subgroup (Geom G) :=
  ((full hG θ p).group.affinePointsTarget (full hG θ p).hom
    (CommAlgCat.of F (AlgebraicClosure F))).range

end Centralizer

/-- Descent of the coset `I_p x`. -/
def IsStableTransporter (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (x : Geom G) : Prop :=
  ∀ σ : Gal F, TwistedConjugacy.boundary (Gal F) x σ ∈ geomStable hG θ p

/-- Labesse III.1.1 in a chart at a rational origin. -/
def StablyConjugate (hG : IsConnectedReductive G) (θ : G ≅ G) (p q : rationalPoints G) : Prop :=
  ∃ x : Geom G, endpoint θ p x = geometricPoint q ∧ IsStableTransporter hG θ p x

/-- `H⁰(F, I_p \ G)` via the geometric quotient and the fixed coset condition. -/
abbrev FixedCosets (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G) :=
  {c : LeftQuotient (geomStable hG θ p) //
    ∀ x : Geom G, Quotient.mk _ x = c → IsStableTransporter hG θ p x}

/-- The subspace `H⁰(F, I_p \ G_p)` inside `H⁰(F, I_p \ G)`. -/
def InCentralizer (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (c : FixedCosets hG θ p) : Prop :=
  ∃ x ∈ geomFull hG θ p, Quotient.mk _ x = c.val

/-- Conjugation by `x` transports the first subgroup to the second after
extension to the algebraic closure, on all test schemes over that field. -/
def TransportsSubgroup (x : Geom G) (A B : SubgroupFunctor G) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F)))
    (s : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (AlgebraicClosure F))))
    (t : U ⟶ G.X), t ∈ A.carrier U ↔ (s ≫ x) * t * (s ≫ x)⁻¹ ∈ B.carrier U

/-- The Galois discrepancy of conjugation by `x` on geometric points. -/
def InnerTransport (x : Geom G) : Prop :=
  ∀ (σ : Gal F) (t : Geom G),
    let a := TwistedConjugacy.boundary (Gal F) x σ
    x * (σ • t) * x⁻¹ = a * (σ • (x * t * x⁻¹)) * a⁻¹

/-- Labesse III.1.2 with the map and its fibre specified on the actual quotient,
and the transport of both centralizers used in III.1.3. -/
def StableConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    Equivalence (StablyConjugate hG θ) ∧
    ∀ p : rationalPoints G,
      (∃ f : FixedCosets hG θ p → {q // StablyConjugate hG θ p q},
        Function.Surjective f ∧
        (∀ c x, Quotient.mk _ x = c.val → geometricPoint (f c).val = endpoint θ p x) ∧
        (∀ c, (f c).val = p ↔ InCentralizer hG θ p c)) ∧
      ∀ (q : rationalPoints G) (x : Geom G), endpoint θ p x = geometricPoint q →
        IsStableTransporter hG θ p x →
        TransportsSubgroup x (SubgroupFunctor.range (stableι hG θ q))
          (SubgroupFunctor.range (stableι hG θ p)) ∧
        TransportsSubgroup x (SubgroupFunctor.range (full hG θ q).hom)
          (SubgroupFunctor.range (full hG θ p).hom) ∧
        InnerTransport x

end Langlands.Stabilization.TwistedElliptic
