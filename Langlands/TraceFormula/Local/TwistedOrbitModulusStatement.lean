import Langlands.TraceFormula.Local.EquisingularJ

/-! # Character moduli in a twisted rational orbit -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- A positive power of the character modulus on representatives is a ratio of
character moduli on the orbit itself. This bounds it over every compact support. -/
def TwistedOrbitModulusStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (_ : IsConnectedReductive G) {θ : G ≅ G} (_ : FiniteGeometricOuterOrder θ)
    {p : rationalPoints G} (C : PointCentralizer θ p) (ω : rationalPoints G →* ℂˣ),
    neutralPoints C.i ≤ ω.ker → Continuous (fun g => (ω g : ℂ)) →
    (∃ k : ℕ, 0 < k ∧ ∃ ξ : rationalPoints G →* ℂˣ, Continuous ξ ∧
      ∀ x, ‖(ω x : ℂ)‖ ^ k = ‖(ξ p : ℂ) / (ξ ((rationalTwist θ).conj x p) : ℂ)‖) ∧
    ∀ S : Set (rationalPoints G), IsCompact S →
      ∃ b : ℝ, ∀ x, (rationalTwist θ).conj x p ∈ S → ‖(ω x : ℂ)‖ ≤ b

end Langlands.TraceFormula.Local
