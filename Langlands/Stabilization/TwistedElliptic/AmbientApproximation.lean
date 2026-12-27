import Langlands.Stabilization.TwistedElliptic.OrbitalPoisson

/-! # Ambient abelianized classes from actual adelic points

Every class of `H⁰ab(𝔸_F, G)` agrees, after projection to
`H⁰ab(𝔸_F/F, I ∖ G)`, with the abelianization of an actual adelic point
of `G`. This yields the detection clause `Kappa.Detects` of
`OrbitalPoissonStatement`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Adelic

universe u

/-- Labesse (2004), IV.1 (from Kneser's theorem at the finite places and real
approximation at the archimedean places). Removing a diagonal cycle
allows one to realize the corrected class by an actual adelic point. -/
def AmbientClassApproximationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ (R : TorusResolution (stableι hG θ p)) (y : R.AmbientH0),
      ∃ (c : R.ambient.cycles) (g : AdelicGroupPoints F G),
        (∀ σ, proj R.Tsc (c.val.2.1 σ) = 1) ∧ proj R.T c.val.2.2 = 1 ∧
        R.HasAmbientAb g (y / R.ambient.classOf c)

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

namespace Kappa

/-- Ambient approximation gives detection by restriction to actual adelic points. -/
theorem detects_of_approximation (h : AmbientClassApproximationStatement.{u})
    (p : EllipticPoint hG θ) (R : Resolution p) : Detects p R := by
  intro κ hκ x
  obtain ⟨c, g, hw, ht, hg⟩ := h hG θ p.val p.property.1 R x
  have hc : R.ambientToClasses (R.ambient.classOf c) = 1 := by
    change R.tori.classes.classOf _ = 1
    rw [← map_one R.tori.classes.classOf]
    apply congrArg
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (funext hw) ?_)
    · funext σ
      exact map_one (proj R.Ssc)
    · exact (congrArg (classMap R.v) ht).trans (map_one _)
  change κ (R.ambientToClasses x) = 1
  have hk : κ (R.ambientToClasses (x / R.ambient.classOf c)) = 1 := hκ g _ hg
  rwa [map_div, hc, div_one] at hk

end Kappa

end Langlands.Stabilization.TwistedElliptic
