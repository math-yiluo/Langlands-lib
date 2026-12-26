import Langlands.Stabilization.TwistedElliptic.QuasiTamagawa

/-! # Inputs for the component normalization of stable centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- For a smooth affine group over a number field, at every place the
components reached by local points are finite in number and at most the
Galois-fixed geometric components, with equality at almost all places
(Labesse 2001, proof of Lemma 1.1, p. 410). -/
def LocalComponentOrdersStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth H.X.hom] [IsAffineHom H.X.hom], Components.HasLocalOrders H

/-- Every Haar measure on the adelic points has a covolume in the sense of
`IsCovolume`. -/
def HasCovolumes {F : Type u} [Field F] [NumberField F]
    (I : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  ∀ m : AdelicMeasure I, m.IsHaarMeasure → ∃ t, IsCovolume m t

/-- The rational points of the stable centralizer of a rational
quasi-semisimple point are a lattice of finite covolume in the norm-one
adelic points, measured through the strip of `IsCovolume`
(Labesse 2001, §1.1, p. 409 and §1.2, p. 411). -/
def StableCovolumeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → HasCovolumes (stable hG θ p)

/-- The component normalization follows from the connected Tamagawa
statement, the quotient-measure statement, reductivity of the identity
component of the stable centralizer over number fields, the local component
orders and the covolume of the stable centralizer. -/
def QuasiTamagawaReductionStatement : Prop :=
  ConnectedTamagawaStatement.{u} → OrbitMeasureStatement.{u} →
    (∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      IsQuasiSemisimple θ p → IsConnectedReductive (identityComponent (stable hG θ p))) →
    LocalComponentOrdersStatement.{u} → StableCovolumeStatement.{u} →
      QuasiTamagawaStatement.{u}

end Langlands.Stabilization.TwistedElliptic
