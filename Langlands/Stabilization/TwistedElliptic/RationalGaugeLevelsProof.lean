import Langlands.Stabilization.TwistedElliptic.RationalGaugeRectangle

/-! # Common gauge normalizations from two arithmetic volume ratios -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {G A B : GroupScheme (Spec (CommRingCat.of F))} {n d : ℕ}

omit [NumberField F] in
theorem SameCharacters.of_common (hA : SameCharacters G A) (hB : SameCharacters G B) :
    SameCharacters A B := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨f, hf⟩ := hB
  refine ⟨e.symm.trans f, fun σ χ => ?_⟩
  simp only [AddEquiv.trans_apply, ← hf]
  apply congrArg f
  apply e.injective
  rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]

private theorem ratio_limit (hsc : SimplyConnectedGaugeRatioStatement.{u})
    (hrel : RelativeGaugeRatioStatement.{u}) (a : GaugeLevel A d) (b : GaugeLevel B d)
    (hAB : SameCharacters A B) (ha : HasConnectedOrder a.reductive a.t)
    (hb : HasConnectedOrder b.reductive b.t) :
    Tendsto (fun s => a.volume s / b.volume s) atTop (𝓝 (a.t / b.t)) := by
  obtain ⟨C, D, e, c, f, ⟨_, _, _, _, hC⟩, ⟨_, _, _, _, hD⟩, hr⟩ :=
    hrel a b hAB a.t b.t a.strip.2.1 b.strip.2.1 ha hb
  have h := hr.mul (hsc hC.isSimplyConnected hD.isSimplyConnected c f)
  rw [mul_one] at h
  exact h.congr fun s => div_mul_cancel₀ _ (div_pos (c.volume_pos s) (f.volume_pos s)).ne'

private theorem product_ratio_limit (a : GaugeLevel A d) (b : GaugeLevel B d)
    (hr : Tendsto (fun s => a.volume s / b.volume s) atTop (𝓝 (a.t / b.t))) :
    Tendsto (fun s => ((b.m.map Subtype.val) b.K).toReal *
      ((∏ p ∈ s, sliceMass a.dm p a.K) / ∏ p ∈ s, sliceMass b.dm p b.K)) atTop
      (𝓝 ((a.m.map Subtype.val) a.K).toReal) := by
  have ha := a.strip.2.1
  have hb := b.strip.2.1
  have ham := a.mass_pos
  have hbm := b.mass_pos
  have h := hr.mul_const (((a.m.map Subtype.val) a.K).toReal * b.t / a.t)
  rw [show a.t / b.t * (((a.m.map Subtype.val) a.K).toReal * b.t / a.t) =
    ((a.m.map Subtype.val) a.K).toReal by field_simp] at h
  refine h.congr fun s => ?_
  have hprod : 0 < ∏ p ∈ s, sliceMass b.dm p b.K := Finset.prod_pos fun p _ => b.sliceMass_pos p
  dsimp only [GaugeLevel.volume]
  field_simp

/-- In each dimension use one reference level for the common character module.
The reference adelic mass is inserted at a single place. -/
private theorem exists_common_factors (hsc : SimplyConnectedGaugeRatioStatement.{u})
    (hrel : RelativeGaugeRatioStatement.{u}) (G : GroupScheme (Spec (CommRingCat.of F))) (d : ℕ) :
    ∃ q : Place F → ℝ≥0, (∀ p, 0 < q p) ∧
      ∀ (A : GroupScheme (Spec (CommRingCat.of F))) (a : GaugeLevel A d),
      SameCharacters G A → HasConnectedOrder a.reductive a.t →
      Tendsto (fun s => ∏ p ∈ s, (q p : ℝ) * sliceMass a.dm p a.K) atTop
        (𝓝 ((a.m.map Subtype.val) a.K).toReal) := by
  classical
  by_cases h : ∃ (B : GroupScheme (Spec (CommRingCat.of F))) (b : GaugeLevel B d),
      SameCharacters G B ∧ HasConnectedOrder b.reductive b.t
  · obtain ⟨B, b, hB, hb⟩ := h
    let p₀ : Place F := .inl (Classical.arbitrary (NumberField.InfinitePlace F))
    let r := fun p => if p = p₀ then ((b.m.map Subtype.val) b.K).toReal else (1 : ℝ)
    have hr (p : Place F) : 0 < r p := by
      dsimp only [r]
      split
      · exact b.mass_pos
      · exact one_pos
    refine ⟨fun p => ⟨r p / sliceMass b.dm p b.K, (div_pos (hr p) (b.sliceMass_pos p)).le⟩,
      fun p => div_pos (hr p) (b.sliceMass_pos p), ?_⟩
    intro A a hA ha
    have hl := product_ratio_limit a b (ratio_limit hsc hrel a b (hA.of_common hB) ha hb)
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop ({p₀} : Finset (Place F))] with s hs
    have hmem : p₀ ∈ s := hs (Finset.mem_singleton_self _)
    have he : ∏ p ∈ s, r p = ((b.m.map Subtype.val) b.K).toReal := by
      rw [Finset.prod_ite_eq' s p₀ (fun _ => ((b.m.map Subtype.val) b.K).toReal), ite_eq_left hmem]
    change _ = ∏ p ∈ s, r p / sliceMass b.dm p b.K * sliceMass a.dm p a.K
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, he]
    ring
  · exact ⟨fun _ => 1, fun _ => one_pos, fun A a hA ha => (h ⟨A, a, hA, ha⟩).elim⟩

/-- Scaling the chart measure and the parameter volume in the chart's
own dimension by the same positive factor preserves the limit. -/
theorem LocalGaugeMeasure.smul {B : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
    {K : Type u} [NontriviallyNormedField K] {S : Subgroup B}
    {M : B → Matrix (Fin n) (Fin n) K} {X : Fin d → Matrix (Fin n) (Fin n) K}
    {vol : ℕ → ℝ → ℝ} {m : Measure S} (h : LocalGaugeMeasure S M X vol m)
    (q : ℕ → ℝ≥0) (hq : 0 < q d) :
    LocalGaugeMeasure S M X (fun k r => (q k : ℝ) * vol k r) (q d • m) := by
  obtain ⟨c, hc, ht⟩ := h
  refine ⟨c, hc, ht.congr fun r => ?_⟩
  rw [Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    mul_div_mul_left _ _ (show (q d : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hq).ne')]

namespace GaugeLevel

variable (a : GaugeLevel A d) (q : ℕ → Place F → ℝ≥0)

private theorem scaled_gauge (hq : ∀ p, 0 < q d p) (p : Place F) :
    GaugeMeasureAt ⊤ a.ρ a.X (fun p k r => (q k p : ℝ) * gaugeBall p k r)
      (fun p => q d p • a.dm p) p := by
  have h := a.gauge p
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalGaugeMeasure.smul h (fun k => q k (.inl w)) (hq (.inl w))
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalGaugeMeasure.smul h (fun k => q k (.inr v)) (hq (.inr v))

private theorem scaled_unitLimit (hq : ∀ p, 0 < q d p)
    (hl : Tendsto (fun s => ∏ p ∈ s, (q d p : ℝ) * sliceMass a.dm p a.K) atTop
      (𝓝 ((a.m.map Subtype.val) a.K).toReal))
    (b : BoxMeasures a.m (fun p => q d p • a.dm p)) : b.UnitLimit := by
  refine ⟨a.K, a.compact, a.nhds, ?_⟩
  have h := tendsto_const_nhds (x := ((a.m.map Subtype.val) a.K).toReal) |>.div hl a.mass_pos.ne'
  rw [div_self a.mass_pos.ne'] at h
  refine h.congr fun s => ?_
  have he (p : Place F) : sliceMass (fun i => q d i • a.dm i) p a.K =
      (q d p : ℝ) * sliceMass a.dm p a.K := by
    simp only [sliceMass, Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
  have hprod : 0 < ∏ p ∈ s, (q d p : ℝ) * sliceMass a.dm p a.K :=
    Finset.prod_pos fun p _ => mul_pos (NNReal.coe_pos.mpr (hq p)) (a.sliceMass_pos p)
  apply (div_eq_iff hprod.ne').mpr
  simpa only [he] using a.mass_eq_away_mul_prod b s

attribute [local instance] gaugeKernelAdd

/-- Use the scaled local factors with the original adelic measure. -/
theorem isGaugeProduct_of_limit (hq : ∀ p, 0 < q d p)
    (hl : Tendsto (fun s => ∏ p ∈ s, (q d p : ℝ) * sliceMass a.dm p a.K) atTop
      (𝓝 ((a.m.map Subtype.val) a.K).toReal)) :
    IsGaugeProduct a.ρ (fun p k r => (q k p : ℝ) * gaugeBall p k r) (a.m.map Subtype.val) := by
  have := a.reductive.smooth
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := a.haar
  let dm := fun p => q d p • a.dm p
  have : ∀ p, (dm p).IsHaarMeasure := by
    intro p
    have := a.slice p
    exact Measure.IsHaarMeasure.nnreal_smul _ (hq p).ne'
  obtain ⟨b⟩ := top_placewise.boxMeasures isClosed_univ a.m dm
  refine ⟨d, a.X, ?_, a.m, dm, b, a.haar, rfl, a.scaled_gauge q hq, a.scaled_unitLimit q hq hl b⟩
  obtain ⟨basis, hX⟩ := a.basis
  rw [hX]
  exact gramOf_det_ne_zero a.ρ a.reductive a.closed basis

end GaugeLevel

end TraceDensity

attribute [local instance] TraceDensity.gaugeKernelAdd

/-- The two equal-dimensional arithmetic limits suffice to normalize the
rational gauge product simultaneously for a fixed character module. -/
theorem rationalGaugeProductReduction : RationalGaugeProductReductionStatement.{u} := by
  intro hsc hrel F _ _ G _
  choose q hq hl using exists_common_factors hsc hrel G
  let vol := fun p k r => (q k p : ℝ) * gaugeBall p k r
  refine ⟨vol, ?_⟩
  intro A hA hGA t ht ho n ρ hρ
  have := hA.smooth
  have := hA.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let basis := Module.finBasis F (Additive (lieKernel A F))
  obtain ⟨a, ha, he⟩ := exists_gaugeLevel hA ht ρ hρ basis
  subst t
  refine ⟨a.m.map Subtype.val, a.strip, ?_⟩
  let P := fun z : Σ k, MatrixRepresentation A (Fin k) =>
    IsGaugeProduct z.2 vol (a.m.map Subtype.val)
  change P ⟨n, ρ⟩
  rw [← he]
  exact a.isGaugeProduct_of_limit q (hq _) (hl _ A a hGA ho)

end Langlands.Stabilization.TwistedElliptic
