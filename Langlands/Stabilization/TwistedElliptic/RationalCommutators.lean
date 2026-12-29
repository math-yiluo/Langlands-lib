import Langlands.Stabilization.TwistedElliptic.RationalGeometricMaps
import Langlands.Stabilization.TwistedElliptic.DiagonalFactors

/-! # The two commutators at a rational base point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

/-- The geometric comparison and a diagonal base factorization realize the
transport correction by commutators with the stable cover factor. -/
def RationalCommutatorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ (P : Enlargement M R) (Q : AdelicPair T),
        ∀ (N : A.GeometricMaps) (O : P.Factorization D (P.constantPoint (onPoints M.i A.k * w))),
          O.Diagonal → (N.tests hG).covers.Base O → (N.tests hG).covers.Commutators Q O φ

/-- The commutator formulas suffice for matching rational representatives. -/
def RationalMatchingReductionStatement : Prop :=
  RationalCommutatorsStatement.{u} → RationalMatchingStatement.{u}

end Langlands.Stabilization.TwistedElliptic
