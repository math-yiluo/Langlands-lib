import Langlands.Stabilization.TwistedElliptic.SpecialCompatibility
import Langlands.Stabilization.TwistedElliptic.ToralFactorTransfer

/-! # Transfer of factorizations between special cosets -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- For related cosets choose representatives and solutions of the two pairs of
cover equations so that the triples match via an extension of the correction
to the enlarged source torus. -/
def SpecialFactorTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group),
    D.Identifies X.point Y.point y →
    ∀ (A : X.R.Alignment Y.R (fun g => y⁻¹ * g * y)) (B : A.Correction)
      (φ : X.R.tori.classes.Transport Y.R.tori.classes), A.Induces B φ →
    X.P.Descent D → Y.P.Descent D →
    ∀ a b, Enlargement.Related D X.P Y.P y a b →
      ∃ (x : WidePoints X.P.H) (z : WidePoints Y.P.H),
        Quotient.mk _ x = a.val ∧ Quotient.mk _ z = b.val ∧
        ∃ (C : X.P.Factorization D x) (C' : Y.P.Factorization D z)
          (d : Gal F × Gal F → WidePoints X.R.Ssc.toGrp) (w : Gal F → WidePoints X.R.Tsc.toGrp)
          (d' : Gal F × Gal F → WidePoints Y.R.Ssc.toGrp) (w' : Gal F → WidePoints Y.R.Tsc.toGrp),
          C.StableEquation d ∧ C.AmbientEquation w ∧ C'.StableEquation d' ∧ C'.AmbientEquation w' ∧
          ∃ K : φ.ToralExtension (classAction X.P.T) (classMap (X.R.r ≫ X.P.incl)) (classMap X.P.v),
            K.Matches (fun σ => proj X.P.T (wideMap X.P.s (C.s σ))) (proj X.P.T C.t)
              (C.triple d w) (C'.triple d' w')

/-- Transfer of the raw defects suffices to compare the assigned classes, given
special space descent. -/
def SpecialRelatedReductionStatement : Prop :=
  SpecialSpaceStatement.{u} → SpecialFactorTransferStatement.{u} → SpecialRelatedStatement.{u}

end Langlands.Stabilization.TwistedElliptic
