import Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues
import Langlands.TraceFormula.L2Factorization.HeckeScalar

/-! # Spherical corner trace ratios for character intertwiners -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.BaseChange
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (hρ : IsAdmissible ρ)

local notation "M" => fixedVectors ρ U.toSubgroup
local notation "H" => Hecke.HeckeAlgebra.Corner μ U hU
local notation "test" => fun f : H =>
  Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ U hU f)

/-- On a line of fixed vectors, a character intertwiner for a character trivial on `U`
gives the corner eigenvalue times the twisted trace of the corner unit. -/
def CharacterTwistedSphericalTraceRatioStatement : Prop :=
  ∀ (ω : G → ℂ) (A : Module.End ℂ V),
    (∀ g x, ρ g (A x) = ω g • A (ρ g x)) → (∀ g ∈ U, ω g = 1) →
    ∀ (hline : Module.finrank ℂ M = 1) (f : H),
      twistedDistribution μ ρ hρ A (test f) =
        cornerCharacter μ hρ.1 U hU hline f * twistedDistribution μ ρ hρ A (test 1)

theorem characterTwistedSphericalTraceRatio :
    CharacterTwistedSphericalTraceRatioStatement μ U hU ρ hρ := by
  intro ω A hA hω hline f
  have hcov g : ρ g ∘ₗ A = ω g • (A ∘ₗ ρ g) := LinearMap.ext (hA g)
  have hpres : ∀ x ∈ M, A x ∈ M := fun _ hx =>
    mem_fixedVectors_of_character_twisted ρ ω A hcov U.toSubgroup hω hx
  have hscalar : Hecke.cornerAction μ ρ hρ.1 U hU f =
      cornerCharacter μ hρ.1 U hU hline f • (1 : Module.End ℂ M) :=
    LinearMap.ext (cornerAction_eq_cornerCharacter_smul μ hρ.1 U hU hline f)
  rw [twistedDistribution_corner_of_preserves_fixedVectors μ ρ hρ A U hU hpres f,
    twistedDistribution_corner_of_preserves_fixedVectors μ ρ hρ A U hU hpres 1,
    hscalar, map_one, LinearMap.smul_comp, map_smul, smul_eq_mul]

end Langlands.TraceFormula
