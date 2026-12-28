import Langlands.Stabilization.TwistedElliptic.AdelicCoverChange
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors

/-! # Aligned factorizations at a rational base point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

variable {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {Q : AdelicPair T}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {e : Geom G → Geom L.group} {A : T.Alignment R e}
    {y₀ : WidePoints P.H} (O : P.Factorization D y₀)

namespace Enlargement.Factorization

/-- Galois action followed by the action of the toral stable factor. -/
def stableTwist (σ : Gal F) : Monoid.End (WidePoints R.CI) :=
  ((P.toAdelicPair.stable_action liftedConjugation).act _
    (P.toAdelicPair.torus_mem (O.s σ))).comp (action R.CI σ)

/-- Galois action followed by conjugation by the residual ambient factor. -/
def ambientTwist (σ : Gal F) : Monoid.End (WidePoints R.CG) :=
  ((P.toAdelicPair.ambient_action liftedConjugation).act (O.residual σ)
    (Subgroup.mem_top _)).comp (action R.CG σ)

/-- The second factor on the left of the ambient equation. -/
def toralTwist (σ : Gal F) : WidePoints R.CG :=
  (P.toAdelicPair.ambient_action liftedConjugation).act (wideMap P.t O.t)
    (Subgroup.mem_top _) (diagonal R.CG (O.U σ))

end Enlargement.Factorization

namespace TorusResolution.Alignment.Covers

variable (E : A.Covers)

/-- A geometric base point has diagonal defects. The conjugators of the
Galois discrepancies of the two comparisons are the factors of this point. -/
structure Base : Prop where
  stable : ∀ σ τ, ∃ n : Geom R.Ssc.toGrp,
    O.k σ * O.stableTwist σ (O.k τ) * wideMap R.s (diagonal R.Ssc.toGrp n) = O.k (σ * τ)
  ambient : ∀ σ, ∃ n : Geom R.Tsc.toGrp,
    wideMap R.lift (O.k σ) * O.ambientTwist σ O.X * wideMap R.tsc (diagonal R.Tsc.toGrp n) =
      O.X * O.toralTwist σ
  stable_gal : ∀ σ g, E.stable (action T.CI σ g) =
    O.k σ * O.stableTwist σ (E.stable g) * (O.k σ)⁻¹
  ambient_gal : ∀ σ g, E.ambient (action T.CG σ g) =
    wideMap R.lift (O.k σ) * O.ambientTwist σ (E.ambient g) * (wideMap R.lift (O.k σ))⁻¹

variable (Q) (φ : T.tori.classes.Transport R.tori.classes)

/-- The action of the aligned torus on the base point's cover factor
measures the Galois discrepancy. Its two commutators give the stable
correction and the full ambient correction on classes. -/
def Commutators : Prop :=
  ∃ K : φ.ToralExtension (classAction Q.T) (classMap (T.r ≫ Q.incl)) (classMap Q.v),
    (∀ σ s, ∃ m : WidePoints R.Ssc.toGrp,
      E.stableAct Q (action Q.S.toGrp σ s) (O.k σ) = O.k σ * wideMap R.s m ∧
        proj R.Ssc m = K.Z σ (proj Q.T (wideMap Q.s s))) ∧
    ∀ σ t, ∃ m : WidePoints R.Tsc.toGrp,
      E.ambientAct Q (action Q.T.toGrp σ t) (wideMap R.lift (O.k σ)) =
        wideMap R.lift (O.k σ) * wideMap R.tsc m ∧
      proj R.Tsc m = R.tori.classes.f (K.Z σ (proj Q.T t)) * φ.V σ (proj T.V (wideMap Q.v t))

variable {Q} {x : WidePoints Q.H} {y : WidePoints P.H}
    (C : Q.Factors x) (C' : P.Factorization D y)

/-- The two cover factors and the three lifted actions of the product of
an aligned representative and the base point. Only the quotient coordinate
is compared modulo geometric points. -/
structure Product : Prop where
  point : C'.X = E.ambient C.X * E.ambientAct Q C.t O.X
  discrepancy : ∀ σ, C'.k σ = E.stable (C.k σ) * E.stableAct Q (C.s σ) (O.k σ)
  stable : ∀ σ g, C'.stableTwist σ g = E.stableAct Q (C.s σ) (O.stableTwist σ g)
  ambient : ∀ σ g, C'.ambientTwist σ g =
    E.ambientAct Q (wideMap Q.s (C.s σ)) (O.ambientTwist σ g)
  toral : ∀ σ, C'.toralTwist σ = E.ambientAct Q C.t (O.toralTwist σ)
  quotient : proj R.V (wideMap P.v C'.t) = φ.c (proj T.V (wideMap Q.v C.t))

end TorusResolution.Alignment.Covers

/-- Geometric comparison before computing either new defect. -/
def RationalFactorGeometryStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ (P : Enlargement M R) (Q : AdelicPair T),
        ∃ (E : A.Covers) (O : P.Factorization D (P.constantPoint (onPoints M.i A.k * w))),
          E.Base O ∧ E.Commutators Q O φ ∧
          ∀ (c : AdelicCoset (stableι hG θ p)) (x : WidePoints Q.H), Q.Presents c x →
            ∀ C : Q.Factors x, ∃ y : WidePoints P.H, P.Corresponds D w c y ∧
              ∃ C' : P.Factorization D y, E.Product O φ C C'

/-- Passage from the geometry of the base point to transfer of the defects. -/
def RationalFactorReductionStatement : Prop :=
  RationalFactorGeometryStatement.{u} → RationalFactorTransferStatement.{u}

end Langlands.Stabilization.TwistedElliptic
