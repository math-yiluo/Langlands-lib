import Langlands.Stabilization.TwistedElliptic.AlignedResolution

/-! # Coroots of the stable centralizer in the fixed torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot

universe u

/-- The coroot comparison in the proof of Labesse II.4.4, p. 495.
Under the aligned map to the fixed torus, a geometric coroot of the simply
connected cover of the derived group of the connected stable centralizer
maps to a norm coroot or, for a multipliable restricted root, its double. -/
def StableCorootImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (X : SpecialData D), X.Elliptic →
    ∀ T : EndoscopicTorus L, T.Elliptic → ∀ (a : T.Alignment X)
      (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp), g ≫ T.j = X.R.f ≫ a.sc.inv →
      ∀ p ∈ pairs X.R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
        X.R.s, ∃ b : T.OrbitRoot,
        p.2 ≫ geomTorusMap g = b.normCoroot ∨
        (b.toRoot.Short ∧ p.2 ≫ geomTorusMap g = b.normCoroot + b.normCoroot)

end Langlands.Stabilization.TwistedElliptic
