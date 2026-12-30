import Langlands.Stabilization.TwistedElliptic.ConnectedTraceProduct
import Langlands.Global.AdelicSiegelDiagonalHeightBound
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Changing the slice measures by factors with product one -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicSiegelFactors

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]

/-- Normalized local absolute value of a rational element. -/
def rationalModulus (q : F) : Place F → ℝ
  | .inl w => ‖infiniteProjection F w (diagonal F q)‖ ^ w.mult
  | .inr v => ‖finiteProjection F v (diagonal F q)‖

theorem rationalModulus_pos {q : F} (hq : q ≠ 0) (p : Place F) : 0 < rationalModulus q p := by
  cases p with
  | inl w =>
    rw [rationalModulus, infiniteProjection_diagonal]
    exact pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap F (InfiniteCompletion F w)).injective).mpr hq)) _
  | inr v =>
    rw [rationalModulus, finiteProjection_diagonal]
    exact norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap F (FiniteCompletion F v)).injective).mpr hq)

theorem hasProd_rationalModulus {q : F} (hq : q ≠ 0) : HasProd (rationalModulus q) 1 := by
  classical
  have hinf := hasProd_fintype (fun w : InfinitePlace F =>
    ‖infiniteProjection F w (diagonal F q)‖ ^ w.mult)
  let f := fun v : FinitePlace F => ‖finiteProjection F v (diagonal F q)‖
  have hs : f.HasFiniteMulSupport := hasFiniteMulSupport_norm_finiteProjection_diagonal F hq
  have hfin : HasProd f (∏ᶠ v, f v) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset f hs (Finset.Subset.refl _)]
    exact hasProd_prod_of_ne_finset_one fun v hv =>
      Classical.byContradiction fun hn => hv (hs.mem_toFinset.mpr hn)
  rw [← prod_norm_diagonal_eq_one F hq]
  exact HasProd.sum (f := rationalModulus q) hinf hfin

/-- Square root of the normalized modulus, evaluated at a rational Gram determinant. -/
def gramFactor (q : F) (p : Place F) : ℝ := Real.sqrt (rationalModulus q p)

theorem gramFactor_pos {q : F} (hq : q ≠ 0) (p : Place F) : 0 < gramFactor q p :=
  Real.sqrt_pos.mpr (rationalModulus_pos hq p)

theorem hasProd_gramFactor {q : F} (hq : q ≠ 0) : HasProd (gramFactor q) 1 := by
  have h : Tendsto (fun s : Finset (Place F) => ∏ p ∈ s, rationalModulus q p) atTop (𝓝 1) :=
    hasProd_rationalModulus hq
  have hs := h.sqrt
  rw [Real.sqrt_one] at hs
  exact hs.congr fun s => Real.sqrt_prod s fun p _ => (rationalModulus_pos hq p).le

theorem mass_toNNReal_smul {B : Type*} [MeasurableSpace B] (m : Measure B) (U : Set B)
    {c : ℝ} (hc : 0 < c) : ((c.toNNReal • m) U).toReal = c * (m U).toReal := by
  rw [Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ hc.le]

namespace BoxMeasures

variable {A : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F A)} {m : Measure S} {dm : ∀ p, Measure (atOnly S p)}
  [IsAffine A.X.left]

/-- Multiply the one-place measures by `w` and divide each outside measure
    by the product over its omitted places. The full measure stays fixed. -/
def rescale (b : BoxMeasures m dm) {w : Place F → ℝ} (hw : ∀ p, 0 < w p) :
    BoxMeasures m (fun p => (w p).toNNReal • dm p) where
  closed := b.closed
  slice_haar p := by
    have := b.slice_haar p
    exact Measure.IsHaarMeasure.nnreal_smul _ (Real.toNNReal_pos.mpr (hw p)).ne'
  away s := ((∏ p ∈ s, w p)⁻¹).toNNReal • b.away s
  away_haar s := by
    have := b.away_haar s
    exact Measure.IsHaarMeasure.nnreal_smul _
      (Real.toNNReal_pos.mpr (inv_pos.mpr (Finset.prod_pos fun p _ => hw p))).ne'
  formula s C U r hU := by
    have hpos : 0 < ∏ p ∈ s, w p := Finset.prod_pos fun p _ => hw p
    rw [b.formula s C U r hU, mass_toNNReal_smul _ _ (inv_pos.mpr hpos)]
    have hslice (p : Place F) :
        sliceMass (fun p => (w p).toNNReal • dm p) p (U p r) = w p * sliceMass dm p (U p r) :=
      mass_toNNReal_smul _ _ (hw p)
    simp_rw [hslice]
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm, inv_mul_cancel₀ hpos.ne', one_mul]

/-- A product-one rescaling preserves the normalization on the outside subgroups. -/
theorem UnitLimit.rescale {b : BoxMeasures m dm} (h : b.UnitLimit)
    {w : Place F → ℝ} (hw : ∀ p, 0 < w p) (hp : HasProd w 1) : (b.rescale hw).UnitLimit := by
  obtain ⟨C, hc, hC, ht⟩ := h
  refine ⟨C, hc, hC, ?_⟩
  have ht' : Tendsto (fun s : Finset (Place F) => ∏ p ∈ s, w p) atTop (𝓝 1) := hp
  have hl := (ht'.inv₀ one_ne_zero).mul ht
  rw [inv_one, one_mul] at hl
  refine hl.congr fun s => ?_
  exact (mass_toNNReal_smul (b.away s) _ (inv_pos.mpr (Finset.prod_pos fun p _ => hw p))).symm

end BoxMeasures
end Langlands.Stabilization.TwistedElliptic.TraceDensity
