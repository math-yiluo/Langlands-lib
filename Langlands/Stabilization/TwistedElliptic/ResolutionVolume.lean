import Langlands.Stabilization.TwistedElliptic.SpecialMeasure

/-! # Existence of normalized volume after changing torus resolutions -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- For a fixed point and inner twist, existence of an enlargement carrying
a normalized volume is independent of the stable model and torus resolution. -/
def ResolutionVolumeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    (dx : P.Volume D), dx.Tamagawa →
    ∀ (N : StableModel L q) (S : TorusResolution N.i),
      ∃ (Q : Enlargement N S) (dy : Q.Volume D), dy.Tamagawa

end Langlands.Stabilization.TwistedElliptic
