import Langlands.Stabilization.TwistedElliptic.FixedWeyl

/-! # Removing the Weyl discrepancy of a torus transporter -/

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Given a quasi-split realization of fixed Weyl actions, a single
twist-fixed point corrects the transporter modulo the reference torus. -/
def FixedWeylCorrectionStatement : Prop :=
  FixedWeylStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (S : EndoscopicTorus L),
    S.Geometric → ∀ y : Geom L.group,
    (∀ σ : Gal F, let n := y⁻¹ * (σ • y)
      (∀ z : Geom L.group, n * z * n⁻¹ ∈ S.incl.range ↔ z ∈ S.incl.range) ∧
      n⁻¹ * geomAut L.twist n ∈ S.incl.range) →
    ∃ x : Geom L.group, geomAut L.twist x = x ∧
      ∀ σ : Gal F, y⁻¹ * (σ • y) * (σ • x)⁻¹ * x ∈ S.incl.range

end Langlands.Stabilization.TwistedElliptic
