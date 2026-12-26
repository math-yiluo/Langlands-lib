import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Geometric inputs for the comparison of elliptic admissible triples

Four statements isolating the geometric steps of Labesse, *Stable twisted trace formula:
elliptic terms* (2004), Proposition IV.3.4, and of the reverse identification in the proof
of V.4.2 (p. 529). The module `AdmissibleTripleReduction` derives
`AdmissibleTripleStatement` from them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Conjugacy of admissible tori through the stable centralizer of the target point,
and twist-fixed transporters between admissible tori (Steinberg). -/
def AmbientToriStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (T S : EndoscopicTorus L),
    T.Geometric → S.Geometric →
    (∀ q r y : Geom L.group, q ∈ T.incl.range → r ∈ S.incl.range →
      (geomChart L.twist).conj y q = r → ∃ g ∈ L.I r, ∃ w, T.Carries S (y * g)⁻¹ w) ∧
    ∀ x w, T.Carries S x w → ∃ b : S.Points, geomAut L.twist (S.incl b * x) = S.incl b * x

/-- The marked maximal torus of the endoscopic group: its centralizer, its position in
stable centralizers of its points, Galois and central invariance of stable centralizers,
conjugacy of maximal tori inside a stable centralizer, and commutation. -/
def AdmissibleTriple.MarkedTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : EllipticEndoscopy L),
    (∀ n : Geom A.M.group, (∀ a, n * A.M.incl a * n⁻¹ = A.M.incl a) → n ∈ A.M.incl.range) ∧
    (∀ c a, A.M.incl a ∈ A.stableGroup (A.M.incl c)) ∧
    (∀ p, ∀ h ∈ A.stableGroup p, h * p = p * h) ∧
    (∀ (σ : Gal F) p, ∀ h ∈ A.stableGroup p, σ • h ∈ A.stableGroup (σ • p)) ∧
    (∀ z p : Geom A.M.group, IsCentralPoint z → A.stableGroup (z * p) = A.stableGroup p) ∧
    ∀ (c a : A.I.T.Target) (m : Geom A.M.group), m * A.M.incl a * m⁻¹ = A.M.incl c →
      ∃ h ∈ A.stableGroup (A.M.incl c), ∃ r : MulAut A.I.T.Target,
        ∀ b, h * m * A.M.incl b * (h * m)⁻¹ = A.M.incl (r b)

/-- Labesse II.4.4–II.4.5 in IV.3.4: the discrepancy of the torus map induced by a
conjugator of admissible pairs lies in the Weyl group of the stable centralizer of the
conorm, and conversely such a discrepancy gives the descent condition. -/
def AdmissibleTriple.WeylComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    {D : TwistedInnerForm θ L} (U V : AdmissibleTriple D) (x : Geom L.group)
    (w : U.A.I.TorusMap V.A.I), U.A.I.T.Carries V.A.I.T x⁻¹ w →
    (U.pair.Carries V.pair x → U.A.I.MatchesRoots V.A.I w ∧
      ∀ σ, U.A.I.discrepancy V.A.I w σ ∈ V.A.centralWeyl V.c) ∧
    (U.A.Carries V.A w →
      (geomChart L.twist).conj x U.pair.base.point = V.pair.base.point →
      (∀ σ, U.A.I.discrepancy V.A.I w σ ∈ V.A.centralWeyl V.c) →
      D.Identifies U.pair.base.point V.pair.base.point x)

/-- Naturality of the canonical transports with respect to `Lift.toEndoscopic`. -/
def TransportNaturalityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    {D : TwistedInnerForm θ L} (X Y : SpecialData D) (A B : EllipticEndoscopy L)
    (a : A.E.torus.Alignment X) (b : B.E.torus.Alignment Y)
    (la : a.Lift A.D.torus) (lb : b.Lift B.D.torus) (x : Geom L.group)
    (C' : X.R.ClassH0 ≃ₜ* Y.R.ClassH0) (w : A.I.TorusMap B.I) (C : A.I.Space ≃ₜ* B.I.Space),
    X.Transports Y x C' → A.I.T.Carries B.I.T x⁻¹ w → A.I.Transports B.I w C →
    ∀ z, C (la.toEndoscopic z) = lb.toEndoscopic (C' z)

end Langlands.Stabilization.TwistedElliptic
