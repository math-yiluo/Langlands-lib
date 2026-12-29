import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.SpecialInfiniteEndpoint

/-! # Neutralization of toral defects over the finite adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic TransporterConcrete

universe u

/-- A torus-valued two-cocycle with compatible inner action on a simply connected
semisimple group admits a neutralization extending prescribed infinite components. -/
def AdelicToralNeutralizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {C H : GroupScheme (Spec (CommRingCat.of F))} (_hC : IsSimplyConnected C)
    (_hH : IsConnectedReductive H) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ C} (_hj : IsMaximalTorus j) (π : C ⟶ H) (I : SubgroupFunctor H),
    (∀ (W : Over (Spec (CommRingCat.of F))) (x : W ⟶ C.X), x ≫ π.hom.hom ∈ I.carrier W) →
    KernelCentral π I.centralizer →
    ∀ (s : Gal F → WidePoints H) (d : Gal F × Gal F → WidePoints T.toGrp),
    IsLocallyConstant s → IsLocallyConstant d →
    (∀ σ, s σ ∈ I.carrier (base F)) →
    (∀ σ, ∃ (c : Cover F) (t : c.U ⟶ T.toGrp.X),
      (c.p ≫ s σ) * ((t ≫ j.hom.hom) ≫ π.hom.hom)⁻¹ ∈ I.centralizer.carrier c.U) →
    (∀ σ τ υ, action T.toGrp σ (d (τ, υ)) * d (σ, τ * υ) = d (σ * τ, υ) * d (σ, τ)) →
    (∀ σ τ, ∃ m ∈ I.centralizer.carrier (base F),
      wideMap π (wideMap j (d (σ, τ))) * s (σ * τ) = m * (s σ * action H σ (s τ))) →
    ∀ k₀ : Gal F → WidePoints C, IsLocallyConstant k₀ →
    (∀ σ τ, ∃ y, LiftedConjugation π I.centralizer (s σ) (action C σ (k₀ τ)) y ∧
      ∀ v, atInfinity C v (k₀ σ * y * wideMap j (d (σ, τ))) = atInfinity C v (k₀ (σ * τ))) →
    ∃ k : Gal F → WidePoints C, IsLocallyConstant k ∧
      (∀ σ v, atInfinity C v (k σ) = atInfinity C v (k₀ σ)) ∧
      ∀ σ τ, ∃ y, LiftedConjugation π I.centralizer (s σ) (action C σ (k τ)) y ∧
        k σ * y * wideMap j (d (σ, τ)) = k (σ * τ)

end Langlands.Stabilization.TwistedElliptic
