import Langlands.Stabilization.TwistedElliptic.TraceDensityScalar

/-! # Simultaneous normalization of adelic Haar measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity.BoxMeasures

open GroupScheme Global Adelic AdelicGroupPoints

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Choose a common normalization within each class of eventually proportional functions.
The scale at a specified index can be left unchanged. -/
theorem normalize_eventually {X Y : Type*} (l : Filter Y) (f : X → Y → ℝ) (x₀ : X) :
    ∃ a : X → ℝ≥0, a x₀ = 1 ∧ (∀ x, a x ≠ 0) ∧
      ∀ (x y : X) (c : ℝ), 0 < c → (∀ᶠ t in l, f x t = c * f y t) →
        ∀ᶠ t in l, (a x : ℝ) * f x t = (a y : ℝ) * f y t := by
  let r : Setoid X :=
    { r := fun x y => ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, f x t = c * f y t
      iseqv := by
        constructor
        · exact fun x => ⟨1, one_pos, Eventually.of_forall fun t => (one_mul _).symm⟩
        · rintro x y ⟨c, hc, h⟩
          refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
          filter_upwards [h] with t ht
          rw [ht, inv_mul_cancel_left₀ hc.ne']
        · rintro x y z ⟨b, hb, h⟩ ⟨c, hc, k⟩
          refine ⟨b * c, mul_pos hb hc, ?_⟩
          filter_upwards [h, k] with t ht kt
          rw [ht, kt, mul_assoc] }
  let q := Quotient.mk r
  have hex (x : X) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in l, f (q x).out t = b * f x t :=
    Quotient.exact (Quotient.out_eq (q x))
  choose b hb he using hex
  refine ⟨fun x => ⟨b x / b x₀, (div_pos (hb x) (hb x₀)).le⟩, ?_, ?_, ?_⟩
  · exact Subtype.ext (div_self (hb x₀).ne')
  · exact fun x heq => (div_pos (hb x) (hb x₀)).ne' (congrArg Subtype.val heq)
  · intro x y c hc h
    have hq : q x = q y := Quotient.sound (show r.r x y from ⟨c, hc, h⟩)
    filter_upwards [he x, he y] with t hx hy
    change b x / b x₀ * f x t = b y / b x₀ * f y t
    rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, ← hx, ← hy, hq]

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
  {S T : Subgroup (AdelicGroupPoints F H)} {m : Measure S} {n : Measure T}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}

/-- Scaling a global Haar measure while keeping the slice measures fixed
scales the outside measures by the same constant. -/
def rescaleGlobal (b : BoxMeasures m dm) (a : ℝ≥0) (ha : a ≠ 0) : BoxMeasures (a • m) dm where
  closed := b.closed
  slice_haar := b.slice_haar
  away s := a • b.away s
  away_haar s := by
    have := b.away_haar s
    exact Measure.IsHaarMeasure.nnreal_smul (b.away s) ha
  formula s C U r hU := by
    rw [Measure.map_smul a measurable_subtype_coe.aemeasurable, Measure.smul_apply,
      Measure.smul_apply, ENNReal.toReal_smul, ENNReal.toReal_smul, b.formula s C U r hU]
    simp only [NNReal.smul_def, smul_eq_mul, mul_assoc]

variable [LocallyOfFiniteType H.X.hom]

/-- On sufficiently large exceptional sets a fixed ambient compact neighborhood
detects the scalar of any comparison preserving the one-place measures. -/
theorem Scales.eventually_eq {s : Finset (Place F)} {e : OutsideEquiv S T s}
    {b : BoxMeasures m dm} {d : BoxMeasures n dn} {c : ℝ} (h : b.Scales d e.equiv c)
    (he : e.PreservesSlices dm dn) {C : Set (AdelicGroupPoints F H)}
    (hc : IsCompact C) (hC : C ∈ 𝓝 1) :
    ∀ᶠ t in atTop, (b.away t (Subtype.val ⁻¹' C)).toReal =
      c * (d.away t (Subtype.val ⁻¹' C)).toReal := by
  filter_upwards [eventually_ge_atTop s, e.eventually_image b.closed d.closed hc hC hc hC]
    with t hst ht
  rw [h.restrict he hst, ht hst]

/-- Given fixed slice measures and initial global Haar measures on a family
of adelic subgroups, normalize the latter so every outside comparison preserving
the slices preserves outside masses. The global measure at `x₀` is unchanged. -/
theorem exists_normalized {X : Type v} (A : X → Subgroup (AdelicGroupPoints F H))
    (m : ∀ x, Measure (A x)) (hm : ∀ x, (m x).IsHaarMeasure)
    (dm : ∀ x p, Measure (atOnly (A x) p)) (b : ∀ x, BoxMeasures (m x) (dm x)) (x₀ : X) :
    ∃ (n : ∀ x, Measure (A x)) (d : ∀ x, BoxMeasures (n x) (dm x)),
      n x₀ = m x₀ ∧ (∀ x, (n x).IsHaarMeasure) ∧
      ∀ (x y : X) (s : Finset (Place F)) (e : OutsideEquiv (A x) (A y) s),
        e.PreservesSlices (dm x) (dm y) → (d x).Scales (d y) e.equiv 1 := by
  obtain ⟨C, hC, hc⟩ := (compact_basis_nhds (1 : AdelicGroupPoints F H)).ex_mem
  let f := fun x t => ((b x).away t (Subtype.val ⁻¹' C)).toReal
  have hf (x : X) (t : Finset (Place F)) : 0 < f x t := by
    have := (b x).away_haar t
    exact mass_pos_of_compact_nhds _
      ((isClosed_outside (b x).closed t).isClosedEmbedding_subtypeVal.isCompact_preimage hc)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : outside (A x) t)) hC)
  obtain ⟨a, ha₀, ha, h⟩ := normalize_eventually atTop f x₀
  refine ⟨fun x => a x • m x, fun x => (b x).rescaleGlobal (a x) (ha x), ?_, ?_, ?_⟩
  · dsimp only
    rw [ha₀, one_smul]
  · intro x
    have := hm x
    exact Measure.IsHaarMeasure.nnreal_smul (m x) (ha x)
  · intro x y s e he
    obtain ⟨c, hc', hscale⟩ := (b x).exists_scales (b y) e.equiv
    have hev := hscale.eventually_eq he hc hC
    obtain ⟨t, ht, ht'⟩ := (hev.and (h x y c hc' hev)).exists
    have heq : (a x : ℝ) * c = a y := by
      apply mul_right_cancel₀ (hf y t).ne'
      rw [mul_assoc, ← show f x t = c * f y t from ht, ht']
    intro E
    change ((a x • (b x).away s) E).toReal = 1 * ((a y • (b y).away s) (e.equiv '' E)).toReal
    rw [one_mul, Measure.smul_apply, Measure.smul_apply, ENNReal.toReal_smul,
      ENNReal.toReal_smul, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      hscale E, ← mul_assoc, heq]

end Langlands.Stabilization.TwistedElliptic.TraceDensity.BoxMeasures
