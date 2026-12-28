import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbital

/-! # Ellipticity and transport for the stable endoscopic orbital integral -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 Adelic Centralizer

universe u

/-- In the adjoint chart of a point linked to an admissible conorm,
the unit is elliptic. -/
def EndoscopicOriginEllipticStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L) (p : A.M.FPoints D)
    (U : AdmissibleTriple D), U.A.Links A D U.point p →
    ∀ φ : A.M.group ≅ A.M.group,
      (∀ x, onPoints φ.hom x = p.val * x * p.val⁻¹) → IsElliptic A.M.reductive φ 1

/-- Stable conjugacy identifies the adelic coset spaces with their normalized measures,
preserving the global sign and the endpoint in the central form. -/
def EndoscopicStableTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L) (p q : A.M.FPoints D),
    A.Stable p.val q.val → ∀ (m : A.OrbitalData D p) (n : A.OrbitalData D q),
      letI := m.dx.topology
      letI := n.dx.topology
      letI := borel (Kappa.Space m.unitPoint)
      letI := borel (Kappa.Space n.unitPoint)
      ∃ e : Kappa.Space m.unitPoint ≃ₜ Kappa.Space n.unitPoint,
        MeasurePreserving e m.dx.measure n.dx.measure ∧
        ∀ c, Kappa.sign n.unitPoint (e c) = Kappa.sign m.unitPoint c ∧
          A.chart D (A.diagonalPoint D q) (Kappa.endpoint n.unitPoint (e c)) =
            A.chart D (A.diagonalPoint D p) (Kappa.endpoint m.unitPoint c)

/-- Reduction to ellipticity of linked points, transport of stable orbits and
the general geometric and measure results for twisted orbital integrals. -/
def EndoscopicOrbitalReductionStatement : Prop :=
  KappaOrbitalStatement.{u} → HomogeneousMeasureStatement.{u} →
    EndoscopicOriginEllipticStatement.{u} → EndoscopicStableTransportStatement.{u} →
      EndoscopicOrbitalStatement.{u}

end Langlands.Stabilization.TwistedElliptic
