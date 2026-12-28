import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalStatement

/-! # Local quasi-semisimplicity of adelic endpoints -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global OrbitalSign

universe u

/-- A quasi-semisimple rational point and every endpoint obtained from it are
quasi-semisimple at all finite and real places. -/
def OrbitalEndpointQuasiSemisimpleStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G) (p : rationalPoints G), IsQuasiSemisimple θ p →
      IsLocallyQuasiSemisimple θ (adelicPoint p) ∧
        ∀ {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
          (c : AdelicCoset i) (δ : AdelicGroupPoints F G),
          c.HasEndpoint θ p δ → IsLocallyQuasiSemisimple θ δ

end Langlands.Stabilization.TwistedElliptic
