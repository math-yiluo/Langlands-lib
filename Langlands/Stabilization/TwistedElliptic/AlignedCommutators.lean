import Langlands.Stabilization.TwistedElliptic.AlignedFactorization
import Langlands.Stabilization.TwistedElliptic.EnlargedCorrection

/-! # Commutators for an aligned torus and a diagonal cover point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global TorusResolution Centralizer GaloisH1

universe u

/-- A diagonal point implementing the Galois discrepancy on the projected torus
realizes both corrections by the two lifted actions. -/
def AlignedCommutatorsStatement : Prop :=
  EnlargedCorrectionStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} {T : TorusResolution i} {L : QuasiSplitChart F}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    {e : Geom G → Geom L.group} (A : T.Alignment R e) (B : A.Correction)
    (φ : T.tori.classes.Transport R.tori.classes), A.Induces B φ →
    ∀ (Q : AdelicPair T) (E : A.Covers) (d : Geom G ≃* Geom L.group),
      (∀ x, d (onPoints T.t x) = onPoints R.t (geomIso A.t x)) →
      ∀ k : Gal F → WidePoints R.CI,
        (∀ σ, ∃ m : Geom T.CI, E.stable (diagonal T.CI m) = k σ ∧
          let g := d (onPoints (T.lift ≫ T.πG ≫ T.dG) m)
          ∀ x, g * onPoints R.t (σ • geomIso A.t x) * g⁻¹ =
            onPoints R.t (geomIso A.t (σ • x))) →
        ∃ K : φ.ToralExtension (classAction Q.T) (classMap (T.r ≫ Q.incl)) (classMap Q.v),
          (∀ σ s, ∃ m : WidePoints R.Ssc.toGrp,
            E.stableAct Q (action Q.S.toGrp σ s) (k σ) = k σ * wideMap R.s m ∧
              proj R.Ssc m = K.Z σ (proj Q.T (wideMap Q.s s))) ∧
          ∀ σ t, ∃ m : WidePoints R.Tsc.toGrp,
            E.ambientAct Q (action Q.T.toGrp σ t) (wideMap R.lift (k σ)) =
              wideMap R.lift (k σ) * wideMap R.tsc m ∧
            proj R.Tsc m =
              R.tori.classes.f (K.Z σ (proj Q.T t)) * φ.V σ (proj T.V (wideMap Q.v t))

end Langlands.Stabilization.TwistedElliptic
