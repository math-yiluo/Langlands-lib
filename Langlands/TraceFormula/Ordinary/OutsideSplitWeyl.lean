import Langlands.TraceFormula.Ordinary.OutsideSymmetry
import Langlands.TraceFormula.Ordinary.OutsideSplitChamber

/-! Weyl conjugation of the split rank-one outside coefficient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.GMFamily
open scoped ComplexConjugate RealInnerProductSpace
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Stabilization.Global
open Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.LocalFactor.PadicAbelian

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- Weyl reflection of the split torus Frobenius classes. -/
def reflection : Equiv.Perm (FrobeniusClass levi) :=
  parameter.symm.trans ((Equiv.inv ℂˣ).trans parameter)

theorem reflection_parameter (t : ℂˣ) : reflection (parameter t) = parameter t⁻¹ := by
  change parameter (parameter.symm (parameter t))⁻¹ = _
  rw [Equiv.symm_apply_apply]

theorem reflection_lift (c : FrobeniusClass levi) :
    weyl * (lift (parameter.symm c)).val * weyl⁻¹ =
      (lift (parameter.symm (reflection c))).val := by
  obtain ⟨t, rfl⟩ := parameter.surjective c
  rw [reflection_parameter, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact weyl_conj_torus t

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V : Finset (FinitePlace K)} (h : ramified χ ⊆ V) (hi : ramified χ⁻¹ ⊆ V)

theorem ramified_inv : ramified χ⁻¹ = ramified χ := by
  ext v
  simp only [ramified, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_iff_not]
  constructor
  · intro hu a ha
    exact inv_eq_one.mp (show (χ.finiteComponent v a)⁻¹ = 1 from hu a ha)
  · intro hu a ha
    change (χ.finiteComponent v a)⁻¹ = 1
    rw [hu a ha, inv_one]

theorem family_inv (v : FinitePlace K) (hv : v ∉ V) :
    (family χ⁻¹ V hi).value v hv = reflection ((family χ V h).value v hv) :=
  (reflection_parameter (χ.finiteComponent v (uniformizerUnit (topologicalData v)))).symm

theorem conjugateFactors (hu : χ.IsUnitary) :
    Satake.ConjugateFactors (upperWeight K) (family χ V h) (family χ⁻¹ V hi) := by
  intro β v hv z
  unfold upperWeight
  rw [(upper_line χ⁻¹ (1 / 2) (by norm_num) hi).block_eq hv,
    (upper_line χ (1 / 2) (by norm_num) h).block_eq hv]
  have e := (Hecke.opposite χ (1 / 2) (by norm_num) hu v).factor (conj z) 0
  rw [starRingEnd_self_apply, Hecke.factor_zero] at e
  rw [Hecke.factor_zero]
  exact e

theorem coefficient_inv (hu : χ.IsUnitary) {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis)
    (x : ↥(axis ⊓ Lᗮ)) : coefficient χ⁻¹ hi L x = coefficient χ h L (-x) :=
  Satake.r_reverse root_set axis_levi upper_chamber (order χ h) (order χ⁻¹ hi)
    (conjugateFactors χ h hi hu) hL x

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
