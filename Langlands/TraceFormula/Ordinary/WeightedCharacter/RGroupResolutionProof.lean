import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupResolution
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupMatrixUnitsProof

/-! # Construction of the R-group resolution from Fourier matrix units -/

noncomputable section

open ContinuousLinearMap

universe u v

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] [Fintype E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R : E →* (H →L[ℂ] H)}

private abbrev Coordinates (Z : Subgroup E) (χ : Z →* ℂˣ) (R : E →* (H →L[ℂ] H)) :=
  Resolution (_root_.id : Label Z χ → Label Z χ) H (fun a => ↥(constituent R a)) R

private theorem agree_on_copies (d : Coordinates Z χ R) {A B : H →L[ℂ] H}
    (h : ∀ a i, A.comp (d.inc a i) = B.comp (d.inc a i)) : A = B := by
  rw [← comp_id A, ← comp_id B, ← d.total]
  simp only [comp_finsetSum, ← comp_assoc, h]

private theorem commute_of_components (d : Coordinates Z χ R) {A : H →L[ℂ] H}
    (T : ∀ a : Label Z χ, constituent R a →L[ℂ] constituent R a)
    (h : ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T a)) (g : E) : Commute A (R g) := by
  change A.comp (R g) = (R g).comp A
  refine agree_on_copies d fun a i => ?_
  rw [comp_assoc, d.action, comp_assoc, h, ← comp_assoc (R g), d.action]
  simp only [comp_finsetSum, comp_smul, h, finsetSum_comp, smul_comp]

private theorem unique_components (d : Coordinates Z χ R)
    (hu : ∀ a i j, (d.inc a i).comp (d.proj a j) = unitOp R a i j)
    (A : H →L[ℂ] H) (h : ∀ (a : Label Z χ) i j, Commute A (unitOp R a i j)) :
    ∃! T : ∀ a : Label Z χ, constituent R a →L[ℂ] constituent R a,
      ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T a) := by
  refine ⟨fun a => (d.proj a (firstCopy a)).comp (A.comp (d.inc a (firstCopy a))), ?_, ?_⟩
  · intro a i
    rw [← comp_assoc, hu, ← comp_assoc, ← ContinuousLinearMap.mul_def,
      ← (h a i (firstCopy a)).eq, ContinuousLinearMap.mul_def, comp_assoc, ← hu,
      comp_assoc, d.retract, ite_eq_left rfl]
    rfl
  · intro T hT
    funext a
    rw [hT, ← comp_assoc, d.retract, ite_eq_left rfl, id_comp]

private def inclusion (R : E →* (H →L[ℂ] H)) (a : Label Z χ) (i : Copies a) :
    constituent R a →L[ℂ] H :=
  (unitOp R a i (firstCopy a)).comp (constituent R a).subtypeL

private theorem fixed (a : Label Z χ) (x : constituent R a) :
    unitOp R a (firstCopy a) (firstCopy a) x = (x : H) := x.property

variable (hm : ∀ (a : Label Z χ) (i j k l : Copies a),
    unitOp R a i j * unitOp R a k l = if j = k then unitOp R a i l else 0)

private def projection (hm : ∀ (a : Label Z χ) (i j k l : Copies a),
    unitOp R a i j * unitOp R a k l = if j = k then unitOp R a i l else 0)
    (a : Label Z χ) (i : Copies a) : H →L[ℂ] constituent R a :=
  (unitOp R a (firstCopy a) i).codRestrict (constituent R a) fun x => by
    change (unitOp R a (firstCopy a) (firstCopy a) * unitOp R a (firstCopy a) i) x = _
    rw [hm, ite_eq_left rfl]
    rfl

private theorem proj_inc (a : Label Z χ) (i j : Copies a) :
    (projection hm a i).comp (inclusion R a j) =
      if i = j then ContinuousLinearMap.id ℂ _ else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (unitOp R a (firstCopy a) i * unitOp R a j (firstCopy a)) x = _
  rw [hm]
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e, fixed]
    rfl
  · rw [ite_eq_right e, ite_eq_right e]
    rfl

private theorem inc_proj (a : Label Z χ) (i j : Copies a) :
    (inclusion R a i).comp (projection hm a j) = unitOp R a i j := by
  change unitOp R a i (firstCopy a) * unitOp R a (firstCopy a) j = _
  rw [hm, ite_eq_left rfl]

private theorem inc_action
    (ha : ∀ (r : E) (a : Label Z χ) (i j : Copies a),
      R r * unitOp R a i j = ∑ k, dualEntry a r k i • unitOp R a k j)
    (r : E) (a : Label Z χ) (i : Copies a) :
    (R r).comp (inclusion R a i) = ∑ j, dualEntry a r j i • inclusion R a j := by
  unfold inclusion
  rw [← comp_assoc, ← ContinuousLinearMap.mul_def, ha, finsetSum_comp]
  simp only [smul_comp]

theorem resolution : ResolutionStatement.{u, v} := by
  intro E _ _ Z χ hZ H _ _ _ R hR
  obtain ⟨hsum, ha, hm, hn, hc⟩ := matrixUnits E Z χ hZ _ R hR
  let d : Coordinates Z χ R := {
    inc := inclusion R
    proj := projection hm
    retract := proj_inc hm
    total := by
      simp only [inc_proj]
      exact hsum
    action := inc_action ha }
  have hu : ∀ a i j, (d.inc a i).comp (d.proj a j) = unitOp R a i j := inc_proj hm
  refine ⟨d, ?_, hu, ?_, ?_⟩
  · intro a
    exact ContinuousLinearMap.ext fun x => fixed a x
  · intro a b hab i j
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (unitOp R a (firstCopy a) i * unitOp R b j (firstCopy b)) x = _
    rw [hn a b hab]
    rfl
  · intro A
    constructor
    · exact fun h => unique_components d hu A ((hc A).mp h)
    · rintro ⟨T, hT, _⟩
      exact commute_of_components d T hT

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
