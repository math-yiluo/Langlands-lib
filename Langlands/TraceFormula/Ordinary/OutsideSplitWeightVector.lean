import Langlands.TraceFormula.Ordinary.OutsideTwistSeparation
import Langlands.TraceFormula.Ordinary.OutsideSplitNormalization

/-! # Distinct dual weight and simultaneous twist for the split torus of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.Global Langlands.GMFamily Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters
open scoped RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open Chamber

/-- The dual weight is the coroot, half of the positive root in these coordinates. -/
def rootScale (_ : ℝ) : ℝ := 1 / 2

theorem rootScale_pos (β : ℝ) : 0 < rootScale β := by norm_num [rootScale]

def axisWeight : axis := scaledRoot axis rootScale 2

theorem axisScaled_val (β : ℝ) : (scaledRoot axis rootScale β).val = 1 / 2 * β := by
  have hz : (restrictedRoot axis β).val = β :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨β, Submodule.mem_top⟩ : axis))
  exact congrArg ((1 / 2 : ℝ) * ·) hz

theorem axisWeight_val : axisWeight.val = 1 := by norm_num [axisWeight, axisScaled_val]

abbrev axisWeights := chamber.image (scaledRoot axis rootScale)

theorem axisWeights_eq : axisWeights = {axisWeight} := Finset.image_singleton _ _

theorem axisWeight_mem (Q : Finset ℝ) : axisWeight ∈ Q.image (scaledRoot axis rootScale) ↔ 2 ∈ Q := by
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp h
  have hv := congrArg Subtype.val he
  rw [axisWeight_val, axisScaled_val] at hv
  rwa [show (2 : ℝ) = β by linarith]

/-- The lower root is used on the reference chamber in the ordered normalization. -/
def axisTest (K : Type) [Field K] [NumberField K] (_ : axisWeights) : Satake.Weight (spectrum K) :=
  (weight K 1 one_ne_zero).inverse

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}

theorem axisTest_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective (Satake.signedVector (axisTest K)) :=
  Satake.signedVector_chamber upper_chamber rootScale_pos _ (c := -1) (fun _ => rfl)

theorem axisTest_star (p : (spectrum K).Family V) : Satake.StarCompatible (axisTest K) p :=
  fun _ _ _ => positive_star.inverse

/-- Twist at the actual value of the dual functional on the coroot. -/
def axisTwist (p : (spectrum K).Family V) (v : Outside V) : Satake.TwistMap (axisTest K) p v where
  twist t := fixed (twistAt v.val (t axisWeight))
  eval t := by
    intro w
    have he : w.val = axisWeight := Finset.mem_singleton.mp (axisWeights_eq ▸ w.property)
    change (negative.α (fixed (twistAt v.val (t axisWeight))) : ℂ) =
      (Satake.block (weight K 1 one_ne_zero).inverse p v.val).argument 0 (t w.val)
    rw [he, negative_fixed, Units.val_inv_eq_inv_val, twistAt_eq, ← Complex.exp_neg,
      EulerBlock.argument_eq]
    simp [Satake.block, Satake.Weight.inverse, weight]

theorem axisTest_pull (K : Type) [Field K] [NumberField K] :
    Satake.supported (Satake.pullWeights rootScale_pos (axisTest K)) chamber = lowerWeight K := by
  funext β
  rw [Satake.supported, ite_eq_left β.property]
  simp only [Satake.pullWeights, axisTest, lowerWeight, upperWeight, Satake.Weight.inverse,
    weight, rootScale, neg_mul, one_mul]

variable (χ : HeckeCharacter K) (h : ramified χ ⊆ V)

theorem axis_order : Satake.FiniteOrder (axisTest K) (family χ V h) :=
  finiteOrder_inverse χ 1 one_ne_zero axisWeights h

theorem distinct_normalizing {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis) :
    Satake.distinct roots rootScale_pos (axisTest K) (family χ V h) (axis_order χ h) L =
      normalizingCoefficient χ h L := by
  have hi : Set.InjOn (scaledRoot axis rootScale) (chamber : Set ℝ) := by
    simp [chamber]
  rw [Satake.distinct_eq root_set axis_levi upper_chamber rootScale_pos (axis_order χ h) hL
    (Finset.Subset.refl chamber) hi rfl]
  unfold normalizingCoefficient
  exact (Satake.r_eq root_set axis_levi upper_chamber _ hL (show Satake.Products
    (Satake.supported (Satake.pullWeights rootScale_pos (axisTest K)) chamber) (family χ V h)
      (lowerL χ V) by rw [axisTest_pull]; exact lower_products χ h)).trans
    (Satake.r_eq root_set axis_levi upper_chamber (lower_order χ h) hL (lower_products χ h)).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
