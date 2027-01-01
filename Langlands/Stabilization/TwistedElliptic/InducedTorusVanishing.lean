import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.GroupScheme.Torus.Induced

/-! # Vanishing of two first cohomology groups of an induced torus -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- Continuous first cohomology vanishes both for the geometric points
and for the geometric adelic classes of an induced torus. The primitives
use the convention `x * (σ x)⁻¹`. -/
def InducedTorusVanishingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsInducedTorus T →
    (∀ c : Gal F → Geom T.toGrp, IsLocallyConstant c →
      (∀ σ τ, c (σ * τ) = c σ * σ • c τ) →
      ∃ x, ∀ σ, c σ = x * (σ • x)⁻¹) ∧
    (∀ c : Gal F → Classes T, IsLocallyConstant c →
      (∀ σ τ, c (σ * τ) = c σ * classAction T σ (c τ)) →
      ∃ x, ∀ σ, c σ = x * (classAction T σ x)⁻¹)

end Langlands.Stabilization.TwistedElliptic
