import Langlands.Stabilization.TwistedElliptic.InnerForm

/-! # Transfer of maximal tori to the quasi-split inner form

Kottwitz, *Rational conjugacy classes in reductive groups* (1982), Corollary 2.2,
over a field of characteristic zero, for the embedding of a maximal torus of `G`
into a quasi-split group `H` given by an inner twist `G_F̄ ≅ H_F̄`. Labesse,
*Stable twisted trace formula: elliptic terms* (2004), Lemma III.3.1, is a
twisted version of the same corollary. The module states the proposition and
does not prove it.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

/-- Let `ψ : G_F̄ ≅ H_F̄` identify a connected reductive group `G` with an inner
form of a quasi-split group `H`, the Galois discrepancy being conjugation by the
cochain `u`. For every maximal torus `t : T → G` over `F`, some point `x` of `H`
over the algebraic closure makes `Int(x) ∘ ψ` restricted to `T` defined over `F`:
each `x u_σ σ(x)⁻¹` lies in the image of `T` under `Int(x) ∘ ψ`. -/
def QuasiSplitTorusTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → IsQuasiSplit H →
    ∀ (ψ : overClosure G ≅ overClosure H) (u : Gal F → Geom H),
      (∀ (σ : Gal F) (g : Geom G),
        geomIso ψ (σ • g) = u σ * (σ • geomIso ψ g) * (u σ)⁻¹) →
      ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ G), IsMaximalTorus t →
        ∃ x : Geom H, ∀ σ : Gal F, ∃ s : Geom T.toGrp,
          x * u σ * (σ • x)⁻¹ = x * geomIso ψ
            (GroupScheme.affinePointsTarget T.toGrp t
              (CommAlgCat.of F (AlgebraicClosure F)) s) * x⁻¹

end Langlands.Stabilization.TwistedElliptic
