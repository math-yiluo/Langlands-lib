import Langlands.Stabilization.TwistedElliptic.EndoscopicSpace

/-! # Group-theoretic inputs for the quasi-split realization of the endoscopic group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GeometricRoot

/-- The value of a geometric character at a geometric point: the point is read as a point of
the base change over the algebraic closure, where the character is evaluated. -/
def value {F : Type u} [Field F] {S : CommGroupScheme (Spec (CommRingCat.of F))} (χ : Ch S)
    (y : Adelic.Points S (AlgebraicClosure F)) : (AlgebraicClosure F)ˣ :=
  Lie.characterValue χ
    ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) S.toGrp (AlgebraicClosure F)).symm y)

end GeometricRoot

/-- A Galois-stable finite reduced root datum on the full geometric lattices of a torus over a
number field is the root datum of a quasi-split group in which the torus is a maximal torus. -/
def TorusRealizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (R : GeometricRoot.Pairs S), IsTorus S.toGrp → GeometricRoot.Reduced R →
    GeometricRoot.Stable R →
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (hH : IsQuasiSplit H) (i : S.toGrp ⟶ H),
      IsMaximalTorus i ∧ GeometricRoot.pairs hH.isConnectedReductive i = R

/-- A geometric point of a maximal torus of a connected reductive group is central exactly
when every root takes the value `1` at it. -/
def CentralRootKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ G), IsMaximalTorus i → ∀ y : Adelic.Points S (AlgebraicClosure F),
      IsCentralPoint (onPoints i y) ↔
        ∀ p ∈ GeometricRoot.pairs hG i, GeometricRoot.value p.1 y = 1

/-- Two quasi-split groups containing the same torus as a maximal torus, with the same roots
and coroots, are isomorphic by an isomorphism that is the identity on the geometric points of
the torus that are central. -/
def CommonTorusComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {H K : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsQuasiSplit H) (hK : IsQuasiSplit K) {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : S.toGrp ⟶ H) (j : S.toGrp ⟶ K), IsMaximalTorus i → IsMaximalTorus j →
    GeometricRoot.pairs hH.isConnectedReductive i = GeometricRoot.pairs hK.isConnectedReductive j →
    ∃ e : H ≅ K, ∀ y : Adelic.Points S (AlgebraicClosure F), IsCentralPoint (onPoints i y) →
      onPoints e.hom (onPoints i y) = onPoints j y

/-- The three group-theoretic inputs give the realization of the endoscopic group. -/
def EndoscopicSpaceReductionStatement : Prop :=
  TorusRealizationStatement.{u} → CentralRootKernelStatement.{u} →
    CommonTorusComparisonStatement.{u} → EndoscopicSpaceStatement.{u}

end Langlands.Stabilization.TwistedElliptic
