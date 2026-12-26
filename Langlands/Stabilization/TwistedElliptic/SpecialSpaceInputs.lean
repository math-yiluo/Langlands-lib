import Langlands.Stabilization.TwistedElliptic.SpecialSpace

/-! # Geometric inputs for the special adelic space

Facts about a connected enlargement, the adelic chart of a twisted inner form and the
adelic homogeneous space at a rational prenorm, used in Labesse, *Stable twisted trace
formula: elliptic terms*, IV.2 (pp. 513–514) and V.3 (pp. 525–526), for the descent of
the special adelic space and for its comparison with the original adelic homogeneous
space. This file states them and does not prove them. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- The Galois orbit maps on geometric adelic points of the enlarged group, of the
connected stable group and of the stable torus are locally constant. -/
def EnlargementWideContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    (∀ x : WidePoints P.H, IsLocallyConstant fun σ : Gal F => action P.H σ x) ∧
    (∀ c : WidePoints P.I, IsLocallyConstant fun σ : Gal F => action P.I σ c) ∧
    (∀ s : WidePoints P.S.toGrp, IsLocallyConstant fun σ : Gal F => action P.S.toGrp σ s)

/-- The connected stable group fixes the special point under twisted conjugation, and
every twisted conjugate of the special point by a geometric adelic point of the
enlargement lies in the image of the quasi-split group. -/
def EnlargementTwistedConjugationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    (∀ c : WidePoints P.I, (wideMap P.i c)⁻¹ * P.constantPoint q *
        wideMap P.twist.hom (wideMap P.i c) = P.constantPoint q) ∧
    ∀ x : WidePoints P.H,
      x⁻¹ * P.constantPoint q * wideMap P.twist.hom x ∈ (wideMap P.j).range

/-- Galois descent for the adelic chart: the Galois conjugate of the image of an adelic
point is given by the cochains of the inner form, every geometric adelic point
transforming in this way is such an image, and the chart and the diagonal map are
injective. -/
def AdelicChartDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L),
    (∀ (δ : Lie.AffinePoints G 𝔸[F]) (σ : Gal F),
      action L.group σ (D.phiAdelic δ) = diagonal L.group ((D.u σ)⁻¹ * D.z σ) *
        D.phiAdelic δ * diagonal L.group (geomAut L.twist (D.u σ))) ∧
    (∀ g : WidePoints L.group, (∀ σ : Gal F, action L.group σ g =
        diagonal L.group ((D.u σ)⁻¹ * D.z σ) * g * diagonal L.group (geomAut L.twist (D.u σ))) →
      ∃ δ : Lie.AffinePoints G 𝔸[F], D.phiAdelic δ = g) ∧
    Function.Injective D.phiAdelic ∧ Function.Injective (diagonal L.group)

/-- At a rational prenorm, the translating point is a transporter to the adelic point of
the rational point, and one of its factorizations represents the trivial class. -/
def RationalBasePointStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    D.IsSpecialPoint q → ∀ (p : rationalPoints G) (w : Geom L.group),
      IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
      (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
      P.IsTransporter D (adelicPoint p) (P.constantPoint w) ∧
        ∃ B : P.Factorization D (P.constantPoint w), B.Represents 1

/-- At a rational prenorm, the correspondence `y ↦ w ψ(y)` matches adelic cosets of the
stable centralizer with cosets of admissible points: every adelic coset corresponds to
an admissible point, the points corresponding to one adelic coset form one coset of the
connected stable group, every admissible point corresponds to an adelic coset, and to
only one. -/
def RationalCosetCorrespondenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (p : rationalPoints G) (w : Geom L.group),
      IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
      (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
      (∀ c : AdelicCoset (stableι hG θ p),
        ∃ x : WidePoints P.H, P.Admissible D x ∧ P.Corresponds D w c x) ∧
      (∀ (c : AdelicCoset (stableι hG θ p)) (x x' : WidePoints P.H),
        P.Corresponds D w c x → (P.Corresponds D w c x' ↔
          Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x' = Quotient.mk _ x)) ∧
      (∀ x : WidePoints P.H, P.Admissible D x →
        ∃ c : AdelicCoset (stableι hG θ p), P.Corresponds D w c x) ∧
      ∀ (c c' : AdelicCoset (stableι hG θ p)) (x : WidePoints P.H),
        P.Corresponds D w c x → P.Corresponds D w c' x → c = c'

/-- At a rational prenorm, an adelic coset and a point corresponding to it have the
same endpoints: the endpoints of the coset are the adelic points to which the point
is a transporter. -/
def RationalCosetEndpointStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (p : rationalPoints G) (w : Geom L.group),
      IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
      (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
      ∀ (c : AdelicCoset (stableι hG θ p)) (x : WidePoints P.H)
        (δ : Lie.AffinePoints G 𝔸[F]), P.Corresponds D w c x →
        (c.HasEndpoint θ p δ ↔ P.IsTransporter D δ x)

end Langlands.Stabilization.TwistedElliptic
