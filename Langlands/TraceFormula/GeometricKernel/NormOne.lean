import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Norm-one tests and positive-centre averaging in the geometric kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "dz" => positiveCentreHaarMeasure F G hG
local notation "π₁" => canonicalNormOneProjection hG

/-- The coordinates in the actual split centre and norm-one subgroup. -/
def centreCoordinates : A ≃ₜ Z × H :=
  (intrinsicNormOneDecomposition F G hG).symm.toHomeomorph.trans
    ((positiveCentreEquiv F G hG).toHomeomorph.prodCongr (Homeomorph.refl _))

theorem centreCoordinates_apply (z : Z) (n : H) :
    centreCoordinates hG (z.val * n.val) = (z, n) := by
  obtain ⟨t, rfl⟩ := (positiveCentreEquiv F G hG).surjective z
  change centreCoordinates hG (intrinsicNormOneDecomposition F G hG (t, n)) = _
  unfold centreCoordinates
  rw [Homeomorph.trans_apply]
  change ((positiveCentreEquiv F G hG).toHomeomorph.prodCongr (Homeomorph.refl H))
    ((intrinsicNormOneDecomposition F G hG).symm
    (intrinsicNormOneDecomposition F G hG (t, n))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem centreCoordinates_snd (x : A) : (centreCoordinates hG x).2 = π₁ x := rfl

/-- Pull back a norm-one restriction, so the function is constant on each
positive-centre fibre. -/
def normOnePullback (f : A → ℂ) (x : A) : ℂ := f (π₁ x).val

theorem normOnePullback_congr {f g : A → ℂ} (h : Set.EqOn f g (H : Set A)) :
    normOnePullback hG f = normOnePullback hG g :=
  funext fun x => h (π₁ x).property

theorem normOnePullback_apply (f : A → ℂ) (x : H) :
    normOnePullback hG f x.val = f x.val := by
  rw [normOnePullback, canonicalNormOneProjection_coe]

/-- Extend by a density in the split-centre variable. -/
def fibreLift (w : Z → ℂ) (f : A → ℂ) (x : A) : ℂ :=
  w (centreCoordinates hG x).1 * normOnePullback hG f x

theorem fibreLift_apply (w : Z → ℂ) (f : A → ℂ) (z : Z) (x : H) :
    fibreLift hG w f (z.val * x.val) = w z * f x.val := by
  rw [fibreLift, normOnePullback, ← centreCoordinates_snd, centreCoordinates_apply]

theorem fibreLift_continuous {w : Z → ℂ} {f : A → ℂ} (hw : Continuous w)
    (hf : Continuous f) : Continuous (fibreLift hG w f) :=
  (hw.comp (centreCoordinates hG).continuous.fst).mul
    (hf.comp (continuous_subtype_val.comp (centreCoordinates hG).continuous.snd))

theorem fibreLift_hasCompactSupport {w : Z → ℂ} {f : A → ℂ} (hw : HasCompactSupport w)
    (hf : HasCompactSupport f) : HasCompactSupport (fibreLift hG w f) := by
  have hx := (isClosed_normOneSubgroup F G).isClosedEmbedding_subtypeVal.isCompact_preimage hf
  have hc := (hw.prod hx).image (centreCoordinates hG).symm.continuous
  refine HasCompactSupport.intro hc fun x h => ?_
  rw [fibreLift, normOnePullback, ← centreCoordinates_snd]
  by_cases hz : (centreCoordinates hG x).1 ∈ tsupport w
  · have hn : (centreCoordinates hG x).2.val ∉ tsupport f := fun hn =>
      h ⟨centreCoordinates hG x, ⟨hz, hn⟩, (centreCoordinates hG).symm_apply_apply x⟩
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem exists_fibreWeight :
    ∃ w : Z → ℂ, Continuous w ∧ HasCompactSupport w ∧ (∫ z, w z ∂dz) = 1 := by
  have hclosed : IsClosed (Z : Set A) := by
    have he : (Z : Set A) = {x : A | (centreCoordinates hG x).2 = 1} := by
      ext x
      constructor
      · intro hx
        have he := centreCoordinates_apply hG ⟨x, hx⟩ 1
        simpa using congrArg Prod.snd he
      · intro hx
        change (centreCoordinates hG x).2 = 1 at hx
        rw [centreCoordinates_snd] at hx
        obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG x
        rw [hx, Subgroup.coe_one, mul_one] at ha
        exact ha.symm ▸ a.property
    rw [he]
    exact isClosed_eq (centreCoordinates hG).continuous.snd continuous_const
  let : LocallyCompactSpace Z := hclosed.locallyCompactSpace
  obtain ⟨w, hc, hn, h1⟩ := exists_continuous_nonneg_pos (1 : Z)
  have hpos : 0 < ∫ z, w z ∂dz :=
    w.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h1
  let m : ℂ := (∫ z, w z ∂dz : ℝ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨fun z => (w z : ℂ) * m⁻¹, (Complex.continuous_ofReal.comp w.continuous).mul
    continuous_const, (hc.comp_left Complex.ofReal_zero).mul_right, ?_⟩
  rw [integral_mul_const, integral_complex_ofReal]
  exact mul_inv_cancel₀ hm

variable [IsAffineHom G.X.hom]

theorem average_mul_centre (f : A → ℂ) (a : Z) (x : A) :
    average hG f (a.val * x) = average hG f x := by
  let φ := fun z : Z => f (z.val * x)
  have he (z : Z) : f (z.val * (a.val * x)) = φ (a * z) := by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G a.property)]
    rfl
  simp only [average, centralAverage, he]
  exact integral_mul_left_eq_self φ a

theorem average_eq_pullback (g : A → ℂ) :
    average hG g = normOnePullback hG (average hG g) := by
  funext x
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG x
  exact (congrArg (average hG g) ha).trans (average_mul_centre hG g a _)

/-- A mass-one density makes the lifted test average exactly to the pullback. -/
theorem average_fibreLift {w : Z → ℂ} (hw : (∫ z, w z ∂dz) = 1) (f : A → ℂ) :
    average hG (fibreLift hG w f) = normOnePullback hG f := by
  rw [average_eq_pullback]
  apply normOnePullback_congr
  intro x hx
  let n : H := ⟨x, hx⟩
  change (∫ z : Z, fibreLift hG w f (z.val * n.val) ∂dz) = f n.val
  simp only [fibreLift_apply, integral_mul_const, hw, one_mul]

end Langlands.TraceFormula.GeometricKernel.Adelic
