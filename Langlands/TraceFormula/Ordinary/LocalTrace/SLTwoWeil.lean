import Langlands.Global.AdelicConstantTermAverage
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGroupKernel
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalHaar
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Inverting the Weil formula for SL₂ and its diagonal subgroup -/

noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure ComplexConjugate
open scoped Pointwise ENNReal NNReal Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

theorem locallyCompact_group : LocallyCompactSpace G := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → F))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

omit [LocallyCompactSpace F] in
/-- SL₂ is perfect since a nontrivially normed field contains a scalar of norm above one. -/
theorem modularCharacter_eq_one [LocallyCompactSpace G] (g : G) : modularCharacterFun g = 1 := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  have hn : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hs : a ^ 2 ≠ 1 := by
    intro h
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    nlinarith
  have hm : g ∈ commutator G := by rw [Matrix.SL2.commutator_eq_top hn hs]; trivial
  have h : (modularCharacter : G →* ℝ≥0).toHomUnits g = 1 :=
    Abelianization.commutator_subset_ker (modularCharacter : G →* ℝ≥0).toHomUnits hm
  exact congrArg Units.val h

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

theorem rightInvariant_group : dg.IsMulRightInvariant := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  constructor
  intro g
  rw [map_right_mul_eq_modularCharacterFun_smul, modularCharacter_eq_one, one_smul]

theorem invInvariant_group : dg.IsInvInvariant := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  exact Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant dg

theorem invInvariant_diagonal : dt.IsInvInvariant := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : dt.IsMulRightInvariant := by
    constructor
    intro t
    simp_rw [diagonal_mul_comm _ t, map_mul_left_eq_self]
  exact Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant dt

/-- Integrate over the translated inverse of the coset `q`. -/
def weilFiber (x : G) (φ : G → ℂ) (q : Q) : ℂ :=
  ∫ t : diagonal F, φ (x * t.val * q.out⁻¹) ∂dt

/-- The group variable in the conjugated test is parametrized by `x * t * q.out⁻¹`. -/
theorem integral_weil_inv (dq : Measure Q) (hw : IsWeilQuotient F dg dt dq)
    (x : G) {φ : G → ℂ} (hi : Integrable φ dg) :
    (∫ y, φ y ∂dg) = ∫ q, weilFiber dt x φ q ∂dq := by
  unfold weilFiber
  have := secondCountable_group (F := F)
  have := invInvariant_group dg
  have := invInvariant_diagonal dt
  have hc : Integrable (fun u => φ (x * u⁻¹)) dg :=
    ((measurePreserving_mul_left dg x).comp (measurePreserving_inv dg)).integrable_comp_of_integrable hi
  calc
    _ = ∫ u, φ (x * u⁻¹) ∂dg := by
      rw [integral_inv_eq_self (fun u => φ (x * u)) dg, integral_mul_left_eq_self]
    _ = ∫ q, ∫ t : diagonal F, φ (x * (q.out * t.val)⁻¹) ∂dt ∂dq := hw _ hc
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      conv_rhs => rw [← integral_inv_eq_self _ dt]
      simp only [_root_.mul_inv_rev, Subgroup.coe_inv, mul_assoc]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
