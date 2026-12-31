import Langlands.Stabilization.TwistedElliptic.EllipticStabilization

/-! # A necessary support condition for simultaneous elliptic stabilization -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Global Centralizer

universe u

/-- Each rational elliptic point is in the adelic closure of the translates of the
special endpoints by the fixed positive split centre. -/
def EllipticStabilizationSupportStatement : Prop :=
  EllipticStabilizationStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (p : EllipticPoint hG θ) (U : Set (AdelicGroupPoints F G)), U ∈ 𝓝 (adelicPoint p.val) →
      ∃ (q : Geom L.group) (M : StableModel L q) (R : TorusResolution M.i)
        (P : Enlargement M R) (δ : AdelicGroupPoints F G) (z : positiveTwistedCentre θ),
        z.val * δ ∈ U ∧ P.LocallyEverywhere D δ

end Langlands.Stabilization.TwistedElliptic
