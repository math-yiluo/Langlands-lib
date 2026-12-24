import Langlands.TraceFormula.Ordinary.OutsideRadical
import Langlands.TraceFormula.Ordinary.OutsideSplitRadicals

/-! # The outside Euler product on either unitriangular Lie space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.Global Langlands.Global.CompletionPadic
open Langlands.LocalFactor Langlands.LocalFactor.PadicAbelian Langlands.Stabilization.Global
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- Use the upper unitriangular subgroup precisely for the positive chamber. -/
def radical (Q : Finset ℝ) : Subgroup (ComplexGL 3) :=
  if 2 ∈ Q then upperRadical else lowerRadical

/-- Conjugation by the torus element of parameter `t` on the given Lie space. -/
def radicalAction (Q : Finset ℝ) (t : ℂˣ) : Module.End ℂ (matrixLie (radical Q)) :=
  (matrixAd (torus t)).restrict (by
    unfold radical
    split
    · rw [lie_upperRadical]
      exact Adjoint.stable positive (torus_mem_levi t 1)
    · rw [lie_lowerRadical]
      exact Adjoint.stable negative (torus_mem_levi t 1))

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}

private theorem root_eq (β : chamber) : β.val = 2 := Finset.mem_singleton.mp β.property

private def chosen (K : Type) [Field K] [NumberField K] (Q : Finset ℝ) :=
  Satake.weights Q (upperWeight K) (fun β => (upperWeight K β).inverse)

local notation "sub" => Finset.Subset.refl chamber

private theorem radical_span (Q : Finset ℝ) (p : (spectrum K).Family V) (v : Outside V) :
    Adjoint.weightSpan (Satake.testAt (chosen K Q) p sub v) Set.univ = matrixLie (radical Q) := by
  let b : chamber := ⟨2, Finset.mem_singleton_self _⟩
  have he : Adjoint.weightSpan (Satake.testAt (chosen K Q) p sub v) Set.univ =
      (Satake.testAt (chosen K Q) p sub v b).space := by
    apply le_antisymm
    · refine iSup₂_le fun β _ => ?_
      rw [show β = b from Subtype.ext (root_eq β)]
    · exact le_iSup₂_of_le b (Set.mem_univ _) le_rfl
  rw [he]
  by_cases h : 2 ∈ Q
  · simp only [Satake.testAt, chosen, Satake.weights, b, ite_eq_left h, radical, lie_upperRadical]
    rfl
  · simp only [Satake.testAt, chosen, Satake.weights, b, ite_eq_right h, radical, lie_lowerRadical]
    rfl

private theorem radical_twist (Q : Finset ℝ) (p : (spectrum K).Family V) (u : ℝ)
    (v : Outside V) : Satake.CentralTwist (chosen K Q) p sub (fun _ => 2 * u) v
      (fixed (twistAt v.val u)) := by
  intro β
  by_cases h : β.val ∈ Q
  · simp only [Satake.testAt, chosen, Satake.weights, ite_eq_left h]
    exact upper_twist p v.val u
  · simp only [Satake.testAt, chosen, Satake.weights, ite_eq_right h]
    refine (lower_twist p v.val u).trans ?_
    rw [EulerBlock.argument_eq, EulerBlock.argument_eq]
    simp only [Satake.block, Satake.Weight.reverse, Satake.Weight.inverse, upperWeight,
      weight, Complex.ofReal_neg]
    congr 1
    ring

/-- The outside adjoint Euler product at the norm twist of a split torus character. -/
theorem radical_product (χ : HeckeCharacter K) (h : ramified χ ⊆ V) (Q : Finset ℝ) (u : ℝ) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (radicalAction Q
        (χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val)) * twistAt v.val u)))
      (Chamber.value chamber (Chamber.select Q (upperL χ V) (lowerL χ V)) (fun _ => 2 * u)) := by
  have hp := ((upper_products χ h).select (lower_products χ h) Q).onSubspace sub
    (fun _ => 2 * u)
    (fun v => lift (χ.finiteComponent v.val (uniformizerUnit (topologicalData v.val))))
    (fun _ => rfl) (fun v => fixed (twistAt v.val u)) (radical_twist Q _ u)
    (fun _ a b _ => Subtype.ext ((root_eq a).trans (root_eq b).symm))
    (fun _ => matrixLie (radical Q)) (radical_span Q _)
  convert hp using 1
  funext v
  congr 1
  ext X : 1
  apply Subtype.ext
  change matrixAd (torus (_ * _)) X.val = matrixAd (torus _ * torus _) X.val
  rw [map_mul]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
