import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGaussCell

/-! # Haar measure in Gauss coordinates on SL₂ -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped NNReal ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [MeasurableSpace F] [BorelSpace F]

/-- For a jointly measurable additive action preserving the measure for every
fixed parameter, a measurable parameter constant on each orbit also gives a
measure preserving transformation on an s-finite space. -/
theorem measurePreserving_orbitShift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (T : F → X → X) (hT : Measurable (Function.uncurry T))
    (hp : ∀ v, (μ.map (T v)) = μ) (ha : ∀ v w x, T v (T w x) = T (v + w) x)
    (b : X → F) (hb : Measurable b) (hi : ∀ v x, b (T v x) = b x) :
    MeasurePreserving (fun x => T (b x) x) μ μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let ν : Measure F := Measure.addHaar
  let A (z : F × X) := (z.1, T z.1 z.2)
  let B (z : F × X) := (b z.2 + z.1, z.2)
  let C (z : F × X) := (z.1, T (-z.1) z.2)
  let D (z : F × X) := (-b z.2 + z.1, z.2)
  have hA : MeasurePreserving A (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hT (ae_of_all _ hp)
  have hC : MeasurePreserving C (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun v => T (-v))
      (hT.comp ((measurable_fst.neg).prodMk measurable_snd)) (ae_of_all _ fun v => hp (-v))
  have hshift (f : X → F) (hf : Measurable f) :
      MeasurePreserving (fun z : F × X => (f z.2 + z.1,z.2)) (ν.prod μ) (ν.prod μ) := by
    have H := (MeasurePreserving.id μ).skew_product (μc := ν) (μd := ν)
      (g := fun x v => f x + v) ((hf.comp measurable_fst).add measurable_snd)
      (ae_of_all _ fun x => map_add_left_eq_self ν (f x))
    exact Measure.measurePreserving_swap.comp (H.comp Measure.measurePreserving_swap)
  have hB : MeasurePreserving B (ν.prod μ) (ν.prod μ) := hshift b hb
  have hD : MeasurePreserving D (ν.prod μ) (ν.prod μ) := hshift _ hb.neg
  have e : D ∘ A ∘ B ∘ C = Prod.map id (fun x => T (b x) x) := by
    ext z <;> simp [A, B, C, D, hi, ha]
  have h := (hD.comp (hA.comp (hB.comp hC))).map_eq
  have hm : Measurable fun x => T (b x) x := hT.comp (hb.prodMk measurable_id')
  rw [e, ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id] at h
  refine ⟨hm, ?_⟩
  ext s hs
  let K := Metric.closedBall (0 : F) 1
  have hn : ν K ≠ 0 := (Measure.measure_pos_of_mem_nhds ν (Metric.closedBall_mem_nhds (0 : F) one_pos)).ne'
  have hf : ν K ≠ ∞ := (isCompact_closedBall (0 : F) 1).measure_ne_top
  have he := congrArg (fun m : Measure (F × X) => m (K ×ˢ s)) h
  simp only [Measure.prod_prod] at he
  exact ENNReal.mul_right_inj hn hf |>.mp he

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "P" => diagonal F × F × F

/-- Group Haar measure transported to the diagonal and the two root coordinates. -/
def gaussMeasure : Measure P := dg.map gaussCoords

theorem map_gaussCell : (gaussMeasure dg).map gaussCell = dg := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  rw [gaussMeasure, Measure.map_map continuous_gaussCell.measurable measurable_gaussCoords,
    Measure.map_congr (show gaussCell ∘ gaussCoords =ᵐ[dg] id from ae_gaussCell dg), Measure.map_id]

theorem finiteOnCompacts_gaussMeasure : IsFiniteMeasureOnCompacts (gaussMeasure dg) := by
  have := locallyCompact_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  constructor
  intro K hK
  rw [gaussMeasure, Measure.map_apply measurable_gaussCoords hK.measurableSet]
  apply lt_of_le_of_lt _ ((hK.image continuous_gaussCell).measure_lt_top (μ := dg))
  apply measure_mono_ae
  filter_upwards [ae_gaussCell dg] with g hg hmem
  exact ⟨gaussCoords g,hmem,hg⟩

private theorem gaussMap (f : P → P) (hf : Measurable f) (g : G → G)
    (hg : MeasurePreserving g dg dg) (he : ∀ p, g (gaussCell p) = gaussCell (f p)) :
    (gaussMeasure dg).map f = gaussMeasure dg := by
  unfold gaussMeasure
  rw [Measure.map_map hf measurable_gaussCoords]
  calc
    _ = dg.map (gaussCoords ∘ g) := by
      apply Measure.map_congr
      filter_upwards [ae_gaussCell dg] with x hx
      simp only [Function.comp_apply]
      conv => rhs; rw [← hx, he, gaussCoords_gaussCell]
    _ = _ := by rw [← Measure.map_map measurable_gaussCoords hg.measurable, hg.map_eq]

theorem map_gaussMeasure_upper (y : F) :
    (gaussMeasure dg).map (fun p => (p.1,p.2.1,y + p.2.2)) = gaussMeasure dg := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := locallyCompact_group (F := F)
  have := rightInvariant_group dg
  have : SFinite (gaussMeasure dg) := by unfold gaussMeasure; infer_instance
  let T (v : F) (p : P) := (p.1,p.2.1,p.2.2 + p.1.val.val 0 0 ^ 2 * v)
  have hm : Measurable (Function.uncurry T) := by
    apply Continuous.measurable
    unfold Function.uncurry T
    fun_prop
  have hp (v : F) : (gaussMeasure dg).map (T v) = gaussMeasure dg :=
    gaussMap dg _ (hm.comp (measurable_const.prodMk measurable_id')) (· * upperShear v)
      ⟨measurable_mul_const _, map_mul_right_eq_self _ _⟩ (gaussCell_upper v)
  have ha (v w : F) (p : P) : T v (T w p) = T (v + w) p := by
    simp [T, mul_add]
    ring
  let b (p : P) := y / (p.1.val.val 0 0 ^ 2)
  have hb : Measurable b := measurable_const.div
    ((Continuous.measurable (show Continuous (fun p : P => p.1.val.val 0 0) by fun_prop)).pow_const 2)
  have he : (fun p => T (b p) p) = fun p : P => (p.1,p.2.1,y + p.2.2) := by
    funext p
    have hn : p.1.val.val 0 0 ≠ 0 := (diagonalEquiv.symm p.1).ne_zero
    simp [T, b, mul_div_cancel₀ _ (pow_ne_zero 2 hn), add_comm]
  rw [← he]
  exact (measurePreserving_orbitShift _ T hm hp ha b hb (fun _ _ => rfl)).map_eq

theorem map_gaussMeasure_translate (t : diagonal F) (x y : F) :
    (gaussMeasure dg).map (fun p => (t * p.1,x + p.2.1,y + p.2.2)) = gaussMeasure dg := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  let L (p : P) := (p.1,x + p.2.1,p.2.2)
  let U (p : P) := (p.1,p.2.1,y + p.2.2)
  let A (p : P) := (t * p.1,p.2)
  have hL : (gaussMeasure dg).map L = gaussMeasure dg :=
    gaussMap dg _ (by unfold L; fun_prop) (lowerShear x * ·)
      ⟨measurable_const_mul _, map_mul_left_eq_self _ _⟩ (gaussCell_left x)
  have hA : (gaussMeasure dg).map A = gaussMeasure dg := by
    apply gaussMap dg _ (by unfold A; fun_prop) (· * t.val)
      ⟨measurable_mul_const _, map_mul_right_eq_self _ _⟩
    intro p
    rw [gaussCell_right, diagonal_mul_comm]
  change (gaussMeasure dg).map (A ∘ L ∘ U) = _
  rw [← Measure.map_map (show Measurable A by unfold A; fun_prop)
    (show Measurable (L ∘ U) by unfold L U; fun_prop),
    ← Measure.map_map (show Measurable L by unfold L; fun_prop)
    (show Measurable U by unfold U; fun_prop), map_gaussMeasure_upper, hL, hA]

/-- Both root coordinates have additive Haar measure, with the torus measured
multiplicatively. The single scalar depends on the choices of the three measures. -/
theorem gaussMeasure_eq (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, gaussMeasure dg = c • dt.prod (μ.prod μ) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have : LocallyCompactSpace (diagonal F) :=
    diagonalEquiv.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have := finiteOnCompacts_gaussMeasure dg
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology (diagonal F) := diagonalEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : SecondCountableTopology F := inferInstance
  have : SecondCountableTopology (P) := inferInstance
  let : AddGroup (diagonal F) := inferInstanceAs (AddGroup (Additive (diagonal F)))
  have : IsTopologicalAddGroup (diagonal F) :=
    inferInstanceAs (IsTopologicalAddGroup (Additive (diagonal F)))
  have : dt.IsAddLeftInvariant := ⟨fun t => map_mul_left_eq_self dt t⟩
  have : dt.IsAddHaarMeasure := by constructor
  have : MeasurableAdd (diagonal F) := inferInstance
  have : (μ.prod μ).IsAddHaarMeasure := inferInstance
  have : (dt.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure dt (μ.prod μ)
  have : (gaussMeasure dg).IsAddLeftInvariant := by
    constructor
    rintro ⟨t,x,y⟩
    exact map_gaussMeasure_translate dg t x y
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul (gaussMeasure dg) (dt.prod (μ.prod μ))⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
