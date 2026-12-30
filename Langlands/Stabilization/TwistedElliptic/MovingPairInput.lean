import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.Stabilization.TwistedElliptic.DegreeOneImage
import Langlands.Stabilization.TwistedElliptic.CochainTransport

/-! # Comparison of degree-one cokernels by projection -/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

namespace TorusResolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- A factorization of `Tsc → V` through a quotient by an anisotropic torus,
with a short exact sequence on adelic classes. -/
structure MovingPair where
  K : CommGroupScheme (Spec (CommRingCat.of F))
  Q : CommGroupScheme (Spec (CommRingCat.of F))
  k : K.toGrp ⟶ R.Tsc.toGrp
  q : R.Tsc.toGrp ⟶ Q.toGrp
  d : Q.toGrp ⟶ R.V.toGrp
  torusK : IsTorus K.toGrp
  torusQ : IsTorus Q.toGrp
  anisotropic : IsAnisotropic K.toGrp
  factor : R.r ≫ R.v = q ≫ d
  inj : Function.Injective (classMap k)
  kernel : ∀ x, classMap q x = 1 ↔ x ∈ (classMap k).range
  surj : Function.Surjective (classMap q)

namespace MovingPair

variable {R} (P : R.MovingPair)

/-- The complex `[Q → V]`, shifted to compute classes in degree one. -/
def pair : CoeffComplex (Gal F) where
  A := Classes P.Q
  B := Classes R.V
  C := PUnit.{u+1}
  α := classAction P.Q
  β := classAction R.V
  «γ» := 1
  f := classMap P.d
  g := 1
  naturalF := classMap_action _
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- Apply `q` to the first coordinate and `v` to the second. -/
def projection : R.shiftedAmbient.Map P.pair where
  a := classMap P.q
  b := classMap R.v
  c := 1
  actA := classMap_action _
  actB := classMap_action _
  actC _ _ := @Subsingleton.elim PUnit.{u+1} _ _ _
  squareF := classMap_square P.factor
  squareG _ := @Subsingleton.elim PUnit.{u+1} _ _ _

variable {I' G' : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I'.X.hom] [IsAffineHom I'.X.hom] {i' : I' ⟶ G'} {S : TorusResolution i'}

/-- Compatible transports of the two pairs. The last equation relates the
corrections for the Galois action, in addition to the two ordinary squares. -/
structure Comparison (P' : S.MovingPair) where
  ambient : R.shiftedAmbient.Transport S.shiftedAmbient
  target : P.pair.Transport P'.pair
  bijTsc : Function.Bijective ambient.a
  bijT : Function.Bijective ambient.b
  bijQ : Function.Bijective target.a
  bijV : Function.Bijective target.b
  first : ∀ x, P'.projection.a (ambient.a x) = target.a (P.projection.a x)
  second : ∀ y, P'.projection.b (ambient.b y) = target.b (P.projection.b y)
  correction : ∀ σ y, P'.projection.a (ambient.U σ y) = target.U σ (P.projection.b y)

end MovingPair
end TorusResolution

/-- Compatible transports of ambient and projected pairs identify the two
cokernel orders when the stable covering tori are anisotropic. -/
def MovingPairComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {I G J H : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
    (P : R.MovingPair) (P' : S.MovingPair), P.Comparison P' →
      IsAnisotropic R.Ssc.toGrp → IsAnisotropic S.Ssc.toGrp → R.d = S.d

end Langlands.Stabilization.TwistedElliptic
