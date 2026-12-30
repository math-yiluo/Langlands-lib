import Langlands.Stabilization.TwistedElliptic.PairExpansionDetection

/-! # The degree-four unitary test for the elliptic pair expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

universe u

/-- The number-field analogue of the matrix hypotheses in
`SpecialPrenormRealizationStatement` puts the identity in the elliptic locus
and obstructs the pair expansion under the indicated global comparison inputs. -/
def PairExpansionUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    (σ : Gal F) (ρ : Geom G →* Matrix (Fin 4) (Fin 4) (AlgebraicClosure F))
    (a : AlgebraicClosure F),
    let P := diagonal ![(1 : AlgebraicClosure F), 1, 1, -1]
    IsQuasiSemisimple θ 1 → σ * σ = 1 → a ^ 4 = -1 → σ a * a = 1 →
    Function.Injective ρ → (∀ t, (ρ t).det = 1) →
    (∀ X : Matrix (Fin 4) (Fin 4) (AlgebraicClosure F), X.det = 1 → ∃ t, ρ t = X) →
    (∀ t, ρ (σ • t) * P * ((ρ t).map σ)ᵀ = P) →
    ρ ((geomIso D.groupIso).symm (D.u σ)) =
      !![0, 0, 0, -a; 0, 0, a, 0; 0, -a, 0, 0; -a, 0, 0, 0] →
    (∀ t, t ∈ geomFull hG θ 1 ↔ ρ t * P * (ρ t)ᵀ = P) →
    IsElliptic hG θ 1 ∧ SplitRegular θ ∧ (∀ q, ¬ D.SpecialPrenorm 1 q) ∧
      (¬ PairExpansion.EllipticPrenorms.{u}) ∧
      (RationalExpansionStatement.{u} → HomogeneousMeasureStatement.{u} →
        EllipticIndexStatement.{u} → OrbitalSignStatement.{u} → OrbitalPoissonStatement.{u} →
        SpecialPairsStatement.{u} → SpecialMeasureStatement.{u} → SpecialComparisonStatement.{u} →
          ¬ PairExpansionStatement.{u})

end Langlands.Stabilization.TwistedElliptic
