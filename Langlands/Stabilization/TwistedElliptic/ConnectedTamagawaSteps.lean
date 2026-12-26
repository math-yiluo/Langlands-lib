import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa

/-! # The cohomological inputs of the connected Tamagawa characterization

Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes* (2001), Theorem 3.5
and Corollary 3.6 (p. 425), express the Tamagawa number of a connected reductive group
`G` over a number field as `#H¹_ab(𝔸_F/F, G) / #ker¹(F, G)`. This module states the
three arithmetic inputs of `ConnectedTamagawaStatement` (finiteness of `ker¹(F, G)`,
existence of a resolution of the identity of `G`, and finiteness and independence of
the order of the ambient abelianized classes) and the implication that assembles them,
together with the existence and uniqueness of strip covolumes, into
`ConnectedTamagawaStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

/-- Borel–Serre: for a connected reductive group over a number field the kernel
`ker¹(F, G)` of localization in Galois cohomology is finite. -/
def ConnectedShaFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → Finite (ShaOne G)

/-- A connected reductive group over a number field admits a torus resolution of its
identity morphism: simply connected covers of the derived group, a maximal torus `T` of
`G` centralizing the image of a maximal torus of the cover, its preimage in the cover and
the quotient torus. -/
def IdentityResolutionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G),
    letI := hG.smooth
    letI := hG.isAffineHom
    Nonempty (TorusResolution (𝟙 G))

/-- Labesse (2001), remark after Theorem 3.5 (p. 425): for connected `G` the group
`H¹_ab(𝔸_F/F, G)` is finite; it does not depend on the resolution used to compute it.
Here it is the ambient class group of a torus resolution of the identity. -/
def AmbientClassOrderStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G),
    letI := hG.smooth
    letI := hG.isAffineHom
    ∀ R : TorusResolution (𝟙 G), Finite R.AmbientClassH1 ∧
      ∀ S : TorusResolution (𝟙 G), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1

/-- The three arithmetic inputs imply the connected Tamagawa characterization. -/
def ConnectedTamagawaReductionStatement : Prop :=
  ConnectedShaFinitenessStatement.{u} → IdentityResolutionStatement.{u} →
    AmbientClassOrderStatement.{u} → ConnectedTamagawaStatement.{u}

end Langlands.Stabilization.TwistedElliptic
