import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass

/-! # Trace estimates from levelwise finite residual spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ} (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG

/-- At each compact open finite level all residual vectors lie in a common
finite-dimensional subspace. There is no restriction at the infinite places. -/
def HasFiniteLevelResidual : Prop :=
  ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
    ∃ S : Submodule ℂ E, FiniteDimensional ℂ S ∧
      fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤ S

variable {hG}

/-- A finite spanning set at each finite level suffices. -/
theorem hasFiniteLevelResidual_of_span
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
      ∃ s : Set E, s.Finite ∧
        fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤ Submodule.span ℂ s) :
    HasFiniteLevelResidual hG := by
  intro U hU
  obtain ⟨s, hs, hle⟩ := h U hU
  exact ⟨_, FiniteDimensional.span_of_finite ℂ hs, hle⟩

/-- The level-dependent dimension gives an exponent-zero counting bound for
any frame, even before choosing the compact subgroup at infinity. -/
theorem HasFiniteLevelResidual.residualCount (h : HasFiniteLevelResidual hG)
    (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d) :
    ResidualCount hG hs X := by
  intro U hU
  obtain ⟨S, hS, hle⟩ := h U hU
  refine ⟨Module.finrank ℂ S, 0, ?_⟩
  intro R _ I _ e he hc hl
  have hm (i : I) : e i ∈ S := by
    obtain ⟨s, -, hi⟩ := hl i
    exact hle ⟨hi.1, hc i⟩
  have ho : Orthonormal ℂ (fun i => (⟨e i, hm i⟩ : S)) := he
  rw [pow_zero, mul_one]
  exact Nat.cast_le.mpr ho.linearIndependent.fintype_card_le_finrank

/-- The residual dimension bound and cuspidal counting imply trace class on
the full canonical discrete spectrum. -/
theorem HasFiniteLevelResidual.canonicalTraceClass (h : HasFiniteLevelResidual hG) :
    CanonicalDiscreteTraceClass hG := by
  obtain ⟨d, hs⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨K, n, X, J, hK, hX⟩ := exists_compact_adaptedFrame hG hs
  exact (residualCount_iff_canonicalTraceClass hX hK).mp (h.residualCount hs X)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
