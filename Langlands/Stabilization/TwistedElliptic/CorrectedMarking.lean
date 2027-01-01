import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization
import Langlands.Stabilization.TwistedElliptic.ResolutionConjugacyInput

/-! # Marking a rational elliptic point before choosing a character -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer GaloisH1 Endoscopy.SimultaneousTransfer

universe u

/-- An adapted rational resolution with an ordinary prenorm and compatible
isomorphisms of the tori, their covers and the quotient tori. -/
def CorrectedMarkingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (p : EllipticPoint hG θ),
    ∃ R : Kappa.Resolution p, IsAnisotropic R.Ssc.toGrp ∧ R.HasFixedData (adjointAt θ p.val) ∧
      ∃ T : EndoscopicTorus L, Nonempty (Corrected.Marking D p R T)

end Langlands.Stabilization.TwistedElliptic
