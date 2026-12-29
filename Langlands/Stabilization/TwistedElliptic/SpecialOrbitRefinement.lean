import Langlands.Stabilization.TwistedElliptic.SpecialFiniteness

/-! # Stable classes within a single geometric orbit -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

/-- The part of `SpecialFinitenessStatement` concerning the splitting of one
geometric orbit into stable classes. The compact set bounds the adelic point
itself. No ellipticity or rationality hypothesis on the orbit is needed here. -/
def SpecialOrbitRefinementStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (q : Geom L.group) (Ω : Set (AdelicGroupPoints F G)),
    IsCompact Ω → ∃ Q : Set (Geom L.group), Q.Finite ∧
      ∀ {r : Geom L.group} (M : StableModel L r) (R : TorusResolution M.i)
        (P : Enlargement M R),
        (∃ y, (geomChart L.twist).conj y q = r) → (∃ δ ∈ Ω, P.LocallyEverywhere D δ) →
        ∃ s ∈ Q, D.StablyConjugateSpecial r s

end Langlands.Stabilization.TwistedElliptic
