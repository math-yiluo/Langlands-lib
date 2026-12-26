import Langlands.Stabilization.TwistedElliptic.ToralFactorTransfer
import Langlands.Stabilization.TwistedElliptic.RationalTransportSteps

/-! # Comparing factors at a rational change of base point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

section

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}

/-- Compare an ordinary factorization and a special factorization before
passing to cohomology. All three identities of transfer hold on coefficients
modulo geometric points. -/
def AdelicPair.Factors.Transfers {x : WidePoints Q.H} (C : Q.Factors x)
    (d : Gal F × Gal F → WidePoints T.Ssc.toGrp) (b : Gal F → WidePoints T.Tsc.toGrp)
    (φ : T.tori.classes.Transport R.tori.classes)
    {y : WidePoints P.H} (C' : P.Factorization D y)
    (d' : Gal F × Gal F → WidePoints R.Ssc.toGrp) (b' : Gal F → WidePoints R.Tsc.toGrp) : Prop :=
  ∃ K : φ.ToralExtension (classAction Q.T) (classMap (T.r ≫ Q.incl)) (classMap Q.v),
    K.Matches (fun σ => proj Q.T (wideMap Q.s (C.s σ))) (proj Q.T C.t)
      (T.tori.projection.triples (C.triple d b)) (C'.triple d' b')

end

/-- Lift an adelic factorization to a corresponding special representative
with matching toral data and defects in the two simply connected covers. -/
def RationalFactorTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ (P : Enlargement M R) (c : AdelicCoset (stableι hG θ p))
        (Q : AdelicPair T) (x : WidePoints Q.H), Q.Presents c x →
        ∀ (C : Q.Factors x) d b, C.Defects d b → C.triple d b ∈ T.tori.adelic.cycles →
          ∃ y : WidePoints P.H, P.Corresponds D w c y ∧
            ∃ (C' : P.Factorization D y) (d' : Gal F × Gal F → WidePoints R.Ssc.toGrp)
              (b' : Gal F → WidePoints R.Tsc.toGrp), C'.StableEquation d' ∧
              C'.AmbientEquation b' ∧ C.Transfers d b φ C' d' b'

/-- Factor transfer implies compatibility of classes, using the descent of
the special space and the independence and cycle laws for a transporter. -/
def RationalClassReductionStatement : Prop :=
  SpecialSpaceStatement.{u} → TransporterClassStatement.{u} →
    RationalFactorTransferStatement.{u} → RationalClassCompatibilityStatement.{u}

end Langlands.Stabilization.TwistedElliptic
