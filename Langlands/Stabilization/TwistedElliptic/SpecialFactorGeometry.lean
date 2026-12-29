import Langlands.Stabilization.TwistedElliptic.SpecialFactorTransfer
import Langlands.Stabilization.TwistedElliptic.AlignedFactorization

/-! # The geometry of two special factorizations -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TorusResolution

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
  {q r : Geom L.group} {M : StableModel L q} {N : StableModel L r}
  {T : TorusResolution M.i} {R : TorusResolution N.i}
  {Q : Enlargement M T} {P : Enlargement N R} {x : WidePoints Q.H} {z : WidePoints P.H}
  {e : Geom L.group → Geom L.group} {A : T.Alignment R e}

namespace TorusResolution.Alignment.Covers

/-- The two geometric translations of the cover factors and their effect on
conjugation. The twists are Galois action followed by toral conjugation. -/
structure SpecialProduct (E : A.Covers) (φ : T.tori.classes.Transport R.tori.classes)
    (C : Q.Factorization D x) (C' : P.Factorization D z)
    (k : Gal F → WidePoints R.CI) (p : WidePoints R.CG) : Prop where
  stable_diag : ∀ g, E.stable g ∈ (diagonal R.CI).range ↔ g ∈ (diagonal T.CI).range
  ambient_diag : ∀ g, E.ambient g ∈ (diagonal R.CG).range ↔ g ∈ (diagonal T.CG).range
  geom_k : ∀ σ, k σ ∈ (diagonal R.CI).range
  geom_p : p ∈ (diagonal R.CG).range
  discrepancy : ∀ σ, C'.k σ = E.stable (C.k σ) * E.stableAct Q.toAdelicPair (C.s σ) (k σ)
  point : C'.X = E.ambient C.X * E.ambientAct Q.toAdelicPair C.t p
  stable : ∀ σ g,
    let l := E.stableAct Q.toAdelicPair (C.s σ) (k σ)
    C'.stableTwist σ (E.stable g) = l⁻¹ * E.stable (C.stableTwist σ g) * l
  ambient : ∀ σ g,
    let l := wideMap R.lift (E.stableAct Q.toAdelicPair (C.s σ) (k σ))
    C'.ambientTwist σ (E.ambient g) = l⁻¹ * E.ambient (C.ambientTwist σ g) * l
  toral : ∀ σ, ∃ u ∈ (diagonal R.CG).range,
    C'.toralTwist σ = E.ambientAct Q.toAdelicPair C.t u
  quotient : proj R.V (wideMap P.v C'.t) = φ.c (proj T.V (wideMap Q.v C.t))

end TorusResolution.Alignment.Covers

/-- Choosing factorizations whose cover factors transform geometrically,
with the correction realized by the action on the translating cochain. -/
def SpecialFactorGeometryStatement : Prop :=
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
            (E : A.Covers) (k : Gal F → WidePoints Y.R.CI) (p : WidePoints Y.R.CG),
          E.SpecialProduct φ C C' k p ∧
          ∃ K : φ.ToralExtension (classAction X.P.T) (classMap (X.R.r ≫ X.P.incl)) (classMap X.P.v),
            (∀ σ s, ∃ m : WidePoints Y.R.Ssc.toGrp,
              E.stableAct X.P.toAdelicPair (action X.P.S.toGrp σ s) (k σ) =
                k σ * wideMap Y.R.s m ∧
              proj Y.R.Ssc m = K.Z σ (proj X.P.T (wideMap X.P.s s))) ∧
            ∀ σ t, ∃ m : WidePoints Y.R.Tsc.toGrp,
              E.ambientAct X.P.toAdelicPair (action X.P.T.toGrp σ t) (wideMap Y.R.lift (k σ)) =
                wideMap Y.R.lift (k σ) * wideMap Y.R.tsc m ∧
              proj Y.R.Tsc m = Y.R.tori.classes.f (K.Z σ (proj X.P.T t)) *
                φ.V σ (proj X.R.V (wideMap X.P.v t))

/-- From geometry and commutators to both defects on adelic classes. -/
def SpecialFactorGeometryReductionStatement : Prop :=
  SpecialFactorGeometryStatement.{u} → SpecialFactorTransferStatement.{u}

end Langlands.Stabilization.TwistedElliptic
