import Langlands.Stabilization.TwistedElliptic.AlignedFactorization

/-! # Comparing enlarged points modulo the two central tori -/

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

namespace TorusResolution.Alignment.Covers

/-- Properties of matching enlarged points used to translate a factorization.
The relation compares points before multiplying by the base point `y₀`. -/
structure Matching (E : A.Covers) (Q : AdelicPair T) (P : Enlargement M R)
    (D : TwistedInnerForm θ L) (w : Geom L.group) (y₀ : WidePoints P.H) where
  rel : WidePoints Q.H → WidePoints P.H → Prop
  mul : ∀ {x x' y y'}, rel x y → rel x' y' → rel (x * x') (y * y')
  inv : ∀ {x y}, rel x y → rel x⁻¹ y⁻¹
  gal : ∀ {x y}, rel x y → ∀ σ, rel (action Q.H σ x)
    (P.discrepancy D y₀ σ * action P.H σ y * (P.discrepancy D y₀ σ)⁻¹)
  cover : ∀ X, rel (wideMap Q.ambientCover X) (wideMap P.ambientCover (E.ambient X))
  torus : ∀ t, ∃ t', rel (wideMap Q.t t) (wideMap P.t t')
  stable : ∀ s y, rel (wideMap (Q.s ≫ Q.t) s) y → ∃ s', y = wideMap P.stableTorus s'
  quotient : ∀ t t', rel (wideMap Q.t t) (wideMap P.t t') →
    wideMap P.v t' = atWide A.c.hom (wideMap Q.v t)
  ambientAct : ∀ t t', rel (wideMap Q.t t) (wideMap P.t t') → ∀ X,
    (P.toAdelicPair.ambient_action liftedConjugation).act (wideMap P.t t')
      (Subgroup.mem_top _) X = E.ambientAct Q t X
  stableAct : ∀ s s', rel (wideMap (Q.s ≫ Q.t) s) (wideMap P.stableTorus s') → ∀ X,
    (P.toAdelicPair.stable_action liftedConjugation).act _
      (P.toAdelicPair.torus_mem s') X = E.stableAct Q s X
  corresponds : ∀ {x y}, rel x y → ∀ c, Q.Presents c x → P.Corresponds D w c (y * y₀)

end TorusResolution.Alignment.Covers

/-- Data at the base point and a relation matching points modulo the auxiliary tori. -/
def RationalMatchingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ (P : Enlargement M R) (Q : AdelicPair T),
        ∃ (E : A.Covers) (O : P.Factorization D (P.constantPoint (onPoints M.i A.k * w))),
          E.Base O ∧ E.Commutators Q O φ ∧ proj R.V (wideMap P.v O.t) = 1 ∧
            Nonempty (E.Matching Q P D w (P.constantPoint (onPoints M.i A.k * w)))

/-- Use matching points to construct the product at every representative. -/
def RationalProductReductionStatement : Prop :=
  RationalMatchingStatement.{u} → RationalFactorGeometryStatement.{u}

end Langlands.Stabilization.TwistedElliptic
