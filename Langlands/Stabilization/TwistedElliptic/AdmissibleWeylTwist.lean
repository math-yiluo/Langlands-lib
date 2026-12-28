import Langlands.Stabilization.TwistedElliptic.MarkedFrame

/-! # Realizing a Weyl twist of an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Realization of a twist of the coinvariant torus with discrepancy in the ambient
Weyl group by a twist-fixed geometric conjugator. -/
def AdmissibleWeylTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (S : EndoscopicTorus L),
    S.Geometric → ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
    ∀ (u : geometric U ≅ geometric S.coinv),
    let w := geomIso (CommGroupScheme.groupIso u)
    (∀ σ : Gal F, ∃ r ∈ S.weyl, ∀ a, r (σ • w a) = w (σ • a)) →
    ∃ x : Geom L.group, geomAut L.twist x = x ∧
      ∀ σ : Gal F, ∃ r, S.Carries S (x⁻¹ * σ • x) r ∧ ∀ a, r (σ • w a) = w (σ • a)

/-- Reduction of the geometric marking to realization of the Weyl twist. -/
def MarkedFrameOfTwistStatement : Prop :=
  AdmissibleWeylTwistStatement.{u} → MarkedFrameStatement.{u}

end Langlands.Stabilization.TwistedElliptic
