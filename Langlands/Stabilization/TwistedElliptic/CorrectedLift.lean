import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization

/-! # Realizing the character of a marked rational point -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Corrected

universe u

/-- Every matching character at a rational marking yields a linked extension
with the same ordinary prenorm in any system for its bracket. -/
def CorrectedLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (ω : Character G) (Q : Set (EllipticEndoscopy L))
    (ha : EndoscopicAutomorphismStatement.{u}), IsEndoscopicSystem D ω Q →
    ∀ (p : EllipticPoint hG θ) (R : Kappa.Resolution p) (T : EndoscopicTorus L)
      (a : Marking D p R T) (κ : Kappa.Matching p R ω),
      ∃ (A : EllipticEndoscopy L) (b : Marking D p R A.E.torus)
        (hr : ∀ z, κ.val (b.toRational z) = A.E.character z) (hm : A.Matches D ω),
        b.X = a.X ∧ ∃ (B : Q) (z : B.val.Classes D ha),
          (Lift.mk p R κ A b hr hm).Links B.val z.out

end Langlands.Stabilization.TwistedElliptic
