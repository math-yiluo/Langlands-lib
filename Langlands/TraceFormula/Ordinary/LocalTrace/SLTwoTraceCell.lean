import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGaussQuotient

/-! # Haar measure in trace coordinates on SL₂ -/

noncomputable section

open Matrix MeasureTheory
open scoped NNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "P" => diagonal F × F × F

/-- The signed permutation taking the first column to the second. -/
def columnSwap (F : Type*) [NontriviallyNormedField F] : SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

/-- Matrix with specified nonzero upper right entry, upper left entry and trace.
The upper right entry is encoded by the first diagonal entry of the torus parameter. -/
def traceCell (p : P) : G := gaussCell (p.1,(p.2.2 - p.2.1) * p.1.val.val 1 1,
    -p.2.1 * p.1.val.val 0 0) * columnSwap F

theorem continuous_traceCell : Continuous (traceCell (F := F)) := by
  have := continuous_gaussCell (F := F)
  unfold traceCell
  fun_prop

theorem traceCell_spec (t : diagonal F) (a z : F) :
    let g := traceCell (t,a,z)
    g.val 0 1 = t.val.val 0 0 ∧ g.val 0 0 = a ∧ Matrix.trace g.val = z := by
  have h : t.val.val 0 0 * t.val.val 1 1 = 1 := (diagonalEquiv.symm t).val_inv
  have h' : t.val.val 1 1 * t.val.val 0 0 = 1 := (diagonalEquiv.symm t).inv_val
  let m := (gaussCell (t,(z - a) * t.val.val 1 1,-a * t.val.val 0 0)).val * (columnSwap F).val
  change m 0 1 = _ ∧ m 0 0 = _ ∧ Matrix.trace m = _
  simp [m, gaussCell_entries, columnSwap, Matrix.trace, Fin.sum_univ_two,
    mul_assoc, h, h']

theorem traceCell_unique {g : G} {t : diagonal F} {a z : F}
    (hb : g.val 0 1 = t.val.val 0 0) (ha : g.val 0 0 = a) (hz : Matrix.trace g.val = z) :
    g = traceCell (t,a,z) := by
  let m := traceCell (t,a,z)
  obtain ⟨hb',ha',hz'⟩ := traceCell_spec t a z
  have h₁ : g.val 0 0 = m.val 0 0 := ha.trans ha'.symm
  have h₂ : g.val 0 1 = m.val 0 1 := hb.trans hb'.symm
  have h₃ : g.val 1 1 = m.val 1 1 := by
    have he : Matrix.trace g.val = Matrix.trace m.val := hz.trans hz'.symm
    simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, h₁, add_right_inj] using he
  have h₄ : g.val 1 0 = m.val 1 0 := by
    have hd : g.val.det = m.val.det := g.property.trans m.property.symm
    have hn : g.val 0 1 ≠ 0 := hb.trans_ne (diagonalEquiv.symm t).ne_zero
    rw [det_fin_two, det_fin_two, h₁, h₃, ← h₂] at hd
    exact mul_left_cancel₀ hn (sub_right_injective hd)
  change g = m
  ext i j
  fin_cases i <;> fin_cases j
  · exact h₁
  · exact h₂
  · exact h₄
  · exact h₃

theorem gaussQuotient_eq_traceCell (γ : diagonal F) (x y : F) {b : F}
    (hb : -eigenGap γ * y = b) (hn : b ≠ 0) :
    splitConjugacy (γ,gaussQuotient (x,y)) = traceCell (torusParameter b,
      γ.val.val 0 0 - b * x,γ.val.val 0 0 + γ.val.val 1 1) := by
  obtain ⟨he, ha, hz⟩ := gaussQuotient_entries γ x y
  apply traceCell_unique _ _ hz
  · rw [he, hb, torusParameter_fst hn]
  · rw [ha, he, hb]

variable [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

private theorem shear_preserving (s : F) :
    MeasurePreserving (fun p : F × F => (p.1,s * p.1 + p.2)) (μ.prod μ) (μ.prod μ) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  exact (MeasurePreserving.id μ).skew_product (g := fun x y => s * x + y)
    (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun x => map_add_left_eq_self μ (s * x))

/-- The change from Gauss parameters to the upper left entry and trace
is a product of four elementary shears. -/
theorem traceShear_preserving (t : diagonal F) :
    MeasurePreserving (fun p : F × F => (-p.2 * t.val.val 1 1,
      p.1 * t.val.val 0 0 - p.2 * t.val.val 1 1)) (μ.prod μ) (μ.prod μ) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let u := t.val.val 1 1
  let b := t.val.val 0 0
  have hu : b * u = 1 := (diagonalEquiv.symm t).val_inv
  let U (p : F × F) := (-u * p.2 + p.1,p.2)
  let L (s : F) (p : F × F) := (p.1,s * p.1 + p.2)
  have hp : MeasurePreserving U (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap.comp
    ((shear_preserving μ (-u)).comp Measure.measurePreserving_swap)
  have e : (fun p : F × F => (-p.2 * u, p.1 * b - p.2 * u)) = L 1 ∘ U ∘ L b ∘ U := by
    ext p
    · simp only [Function.comp_apply, U, L]
      linear_combination (p.1 - u * p.2) * hu
    · simp only [Function.comp_apply, U, L]
      linear_combination (p.1 + p.2 - u * p.2) * hu
  change MeasurePreserving (fun p : F × F => (-p.2 * u, p.1 * b - p.2 * u)) _ _
  rw [e]
  exact (shear_preserving μ 1).comp (hp.comp ((shear_preserving μ b).comp hp))

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

theorem map_traceCell {c : ℝ≥0} (hc : gaussMeasure dg = c • dt.prod (μ.prod μ)) :
    (c • dt.prod (μ.prod μ)).map traceCell = dg := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  have := sigmaFinite_diagonal dt
  let S (p : P) : P := (p.1,-p.2.2 * p.1.val.val 1 1,
    p.2.1 * p.1.val.val 0 0 - p.2.2 * p.1.val.val 1 1)
  have hp : MeasurePreserving S (dt.prod (μ.prod μ)) (dt.prod (μ.prod μ)) := by
    refine (MeasurePreserving.id dt).skew_product (g := fun t p => (S (t,p)).2) ?_
      (ae_of_all _ fun t => (traceShear_preserving μ t).map_eq)
    apply Continuous.measurable
    unfold Function.uncurry S
    fun_prop
  have e : traceCell ∘ S = (· * columnSwap F) ∘ gaussCell := by
    funext p
    have h : p.1.val.val 0 0 * p.1.val.val 1 1 = 1 := (diagonalEquiv.symm p.1).val_inv
    have h' : p.1.val.val 1 1 * p.1.val.val 0 0 = 1 := (diagonalEquiv.symm p.1).inv_val
    simp [traceCell, S, mul_assoc, h, h']
  have hs : (c • dt.prod (μ.prod μ)).map S = c • dt.prod (μ.prod μ) := by
    rw [Measure.map_smul, hp.map_eq]
    exact hp.measurable.aemeasurable
  rw [← hs, Measure.map_map continuous_traceCell.measurable hp.measurable, e,
    ← Measure.map_map (measurable_mul_const _) continuous_gaussCell.measurable,
    ← hc, map_gaussCell, map_mul_right_eq_self]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
