import Langlands.Analysis.SmoothCoordinatePolynomialApproximationStatement
import Langlands.Global.ArchimedeanIwasawaChart
import Langlands.Representation.Archimedean.CompactOrbitSmoothness
import Langlands.TraceFormula.ArchimedeanCompactPolynomialReproducingWeight
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassFromPolynomialAverages

/-! # Quantitative compact polynomial smoothing of archimedean kernels -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean Langlands.Analysis

universe uF uE

variable {F : Type uF} [Field F] [NumberField F] {n : ℕ}

local notation "A" => ArchimedeanMatrix F n
local notation "G" => InfiniteAdelicGL F n
local notation "K" => standardInfiniteCompact F n
local notation "J" => Fin (Module.finrank ℝ (ArchimedeanMatrix F n))
local notation "P" => MvPolynomial J ℂ

private def matrixCoordinate (g : G) : A := (archimedeanGLCoordinates F n g).val

omit [NumberField F] in
private theorem continuous_matrixCoordinate : Continuous (matrixCoordinate (F := F) (n := n)) :=
  Units.continuous_val.comp (archimedeanGLCoordinates F n).continuous

private def zeroExtendedKernel (f : SmoothCompactKernel F n) : A → ℂ :=
  (Set.range (Units.val : (ArchimedeanGL F n) → A)).indicator (coordinateExtension F n f.val)

private theorem zeroExtendedKernel_apply (f : SmoothCompactKernel F n) (g : G) :
    zeroExtendedKernel f (matrixCoordinate g) = f.val.val g := by
  unfold zeroExtendedKernel matrixCoordinate
  rw [Set.indicator_of_mem (mem_range_self _), coordinateExtension_apply,
    ContinuousMulEquiv.symm_apply_apply]

private theorem contDiff_zeroExtendedKernel (f : SmoothCompactKernel F n) :
    ContDiff ℝ ∞ (zeroExtendedKernel f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases ha : a ∈ Set.range (Units.val : ArchimedeanGL F n → A)
  · obtain ⟨g, rfl⟩ := ha
    refine (coordinateExtension_contDiffAt F n f.val g).congr_of_eventuallyEq ?_
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds (mem_range_self g)] with b hb
    exact Set.indicator_of_mem hb _
  · let S := matrixCoordinate '' tsupport f.val.val
    have hS : IsCompact S := f.property.image continuous_matrixCoordinate
    have hnot : a ∉ S := by
      rintro ⟨g, _, rfl⟩
      exact ha (mem_range_self (archimedeanGLCoordinates F n g))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hnot] with b hb
    by_cases hc : b ∈ Set.range (Units.val : ArchimedeanGL F n → A)
    · obtain ⟨g, rfl⟩ := hc
      let x := (archimedeanGLCoordinates F n).symm g
      have hx : matrixCoordinate x = g.val := by simp [matrixCoordinate, x]
      rw [← hx, zeroExtendedKernel_apply]
      by_contra hnz
      exact hb ⟨x, subset_tsupport _ hnz, hx⟩
    · exact Set.indicator_of_notMem hc _

omit [NumberField F] in
private theorem star_compactMatrix (k : K) : star (compactMatrix F n k) = matrixCoordinate k.val⁻¹ := by
  exact (compactMatrix_inv F n k).symm

private theorem zeroExtendedKernel_compactTranslate (f : SmoothCompactKernel F n) (k : K) (g : G) :
    zeroExtendedKernel f (star (compactMatrix F n k) * matrixCoordinate g) = f.val.val (k.val⁻¹ * g) := by
  have h : matrixCoordinate (k.val⁻¹ * g) = matrixCoordinate k.val⁻¹ * matrixCoordinate g := by
    simp only [matrixCoordinate, map_mul, Units.val_mul]
  rw [star_compactMatrix, ← h, zeroExtendedKernel_apply]

private def compactSupportSet (f : SmoothCompactKernel F n) : Set G :=
  (K : Set G) * tsupport f.val.val

private theorem compact_compactSupportSet (f : SmoothCompactKernel F n) :
    IsCompact (compactSupportSet f) := (isCompact_standardInfiniteCompact F n).mul f.property

private theorem test_eq_zero_outside (f : SmoothCompactKernel F n) {g : G}
    (hg : g ∉ compactSupportSet f) (k : K) : f.val.val (k.val⁻¹ * g) = 0 := by
  by_contra hnz
  exact hg (Set.mem_mul.mpr ⟨k.val, k.property, k.val⁻¹ * g, subset_tsupport _ hnz,
    mul_inv_cancel_left _ _⟩)

section CompactIntegral

variable [MeasurableSpace (standardInfiniteCompact F n)] [hνB : BorelSpace (standardInfiniteCompact F n)]
  (ν : Measure (standardInfiniteCompact F n)) [hνf : IsFiniteMeasure ν]

private def compactLeftAverage (f : SmoothCompactKernel F n) (w : C(K, ℂ)) (g : G) : ℂ :=
  ∫ k, w k * f.val.val ((k : G)⁻¹ * g) ∂ν

include hνB hνf in
private theorem continuous_compactLeftAverage (f : SmoothCompactKernel F n) (w : C(K, ℂ)) :
    Continuous (compactLeftAverage ν f w) := by
  have hf := Langlands.Global.ArchimedeanGL.continuous F n f.val
  let v (g : G) : C(K, ℂ) := ⟨fun k => w k * f.val.val ((k : G)⁻¹ * g),
    w.continuous.mul (hf.comp ((continuous_inv.comp continuous_subtype_val).mul continuous_const))⟩
  have hv : Continuous v := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (w.continuous.comp continuous_snd).mul (hf.comp
      (((continuous_inv.comp continuous_subtype_val).comp continuous_snd).mul continuous_fst))
  exact (compactBochnerIntegral ν).continuous.comp hv

omit hνB hνf in
private theorem compactLeftAverage_zero_outside (f : SmoothCompactKernel F n) (w : C(K, ℂ))
    {g : G} (hg : g ∉ compactSupportSet f) : compactLeftAverage ν f w g = 0 := by
  simp only [compactLeftAverage, test_eq_zero_outside f hg, mul_zero, integral_zero]

omit hνB hνf in
private theorem compactLeftAverage_hasCompactSupport (f : SmoothCompactKernel F n) (w : C(K, ℂ)) :
    HasCompactSupport (compactLeftAverage ν f w) :=
  HasCompactSupport.intro (compact_compactSupportSet f) (fun _ => compactLeftAverage_zero_outside ν f w)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace (InfiniteAdelicGL F n)] [hμB : BorelSpace (InfiniteAdelicGL F n)]
  (μ : Measure (InfiniteAdelicGL F n)) [hμ : μ.IsHaarMeasure]
  (π : InfiniteAdelicGL F n →* (E →L[ℂ] E)) (hπ : IsUnitaryRepresentation π)

include hνB hνf hμB hμ in
private theorem compactPolynomialAverage_integratedKernel_apply (f : SmoothCompactKernel F n)
    (p : P) (x : E) :
    compactPolynomialAverage ν π hπ.1 p (integratedKernel μ π hπ f x) =
      ∫ g, compactLeftAverage ν f (compactCoordinatePolynomial F n p) g • π g x ∂μ := by
  let w := compactCoordinatePolynomial F n p
  let integrand (k : K) (g : G) : E := (w k * f.val.val ((k : G)⁻¹ * g)) • π g x
  have hf := Langlands.Global.ArchimedeanGL.continuous F n f.val
  have hπx : Continuous (fun g => π g x) := hπ.1.comp (continuous_id.prodMk continuous_const)
  have hv : Continuous (Function.uncurry integrand) :=
    ((w.continuous.comp continuous_fst).mul (hf.comp
      (((continuous_inv.comp continuous_subtype_val).comp continuous_fst).mul continuous_snd))).smul
        (hπx.comp continuous_snd)
  have hvc : HasCompactSupport (Function.uncurry integrand) :=
    HasCompactSupport.intro (isCompact_univ.prod (compact_compactSupportSet f)) (by
      rintro ⟨k, g⟩ hg
      have hnot : g ∉ compactSupportSet f := fun hh => hg ⟨Set.mem_univ _, hh⟩
      simp [integrand, test_eq_zero_outside f hnot k])
  have hI : Integrable (fun g => f.val.val g • π g x) μ :=
    (hf.smul hπx).integrable_of_hasCompactSupport (f.property.smul_right)
  have hinner (k : K) : ∫ g, integrand k g ∂μ = w k • π k.val (integratedKernel μ π hπ f x) := by
    rw [← integral_mul_left_eq_self (integrand k) k.val]
    simp only [integrand, inv_mul_cancel_left, map_mul, mul_apply_eq_comp, mul_smul]
    have he := (π k.val).integral_comp_comm hI
    simp only [map_smul] at he
    rw [integral_smul, integratedKernel_isIntegratedOperator μ π hπ f x, he]
  rw [compactPolynomialAverage_apply]
  calc
    ∫ k, w k • π k.val (integratedKernel μ π hπ f x) ∂ν = ∫ k, ∫ g, integrand k g ∂μ ∂ν := by
      simp_rw [hinner]
    _ = ∫ g, ∫ k, integrand k g ∂ν ∂μ := integral_integral_swap_of_hasCompactSupport hv hvc
    _ = _ := by
      congr 1 with g
      unfold integrand compactLeftAverage
      rw [integral_smul_const]

end CompactIntegral

section Approximation

variable [MeasurableSpace (standardInfiniteCompact F n)] [hνB : BorelSpace (standardInfiniteCompact F n)]
  (ν : Measure (standardInfiniteCompact F n)) [hν : ν.IsHaarMeasure] [hprob : IsProbabilityMeasure ν]

include hνB hν hprob in
private theorem exists_rapid_compactLeftAverages
    (hApprox : SmoothCoordinatePolynomialApproximationStatement.{0, uF})
    (f : SmoothCompactKernel F n) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ → P,
      (∀ m, (p m).totalDegree ≤ Module.finrank ℝ A * m) ∧
      ∀ m g, ‖f.val.val g - compactLeftAverage ν f (compactCoordinatePolynomial F n (p m)) g‖ ≤
        C / ((m : ℝ) + 1) ^ q := by
  let d := Module.finrank ℝ A
  let e := (Module.finBasis ℝ A).equivFun.toContinuousLinearEquiv
  let profile (z : (J → ℝ) × A) := zeroExtendedKernel f (star (e.symm z.1) * z.2)
  have hstar : ContDiff ℝ ∞ (star : A → A) :=
    ((starLinearEquiv ℝ : A ≃ₗ[ℝ] A).toLinearMap.toContinuousLinearMap).contDiff
  have hp : ContDiff ℝ ∞ profile :=
    (contDiff_zeroExtendedKernel f).comp ((hstar.comp (e.symm.contDiff.comp contDiff_fst)).mul
      contDiff_snd)
  let S := matrixCoordinate '' compactSupportSet f
  have hS : IsCompact S := (compact_compactSupportSet f).image continuous_matrixCoordinate
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (e.continuous.comp (compactMatrix F n).continuous).continuousOn
  let r := max R 0 + 1
  have hr : 0 < r := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have hbox (k : K) (i : J) : |e (compactMatrix F n k) i| ≤ r := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (e (compactMatrix F n k)) i).trans
      ((hR k (mem_univ _)).trans ((le_max_left _ _).trans (by dsimp [r]; linarith)))
  obtain ⟨C, hC, Q, hdeg, herror⟩ := hApprox J A S hS r hr profile hp (q + d)
  choose p hpdeg hrepro hpnorm using fun m : ℕ =>
    exists_compactPolynomialReproducingWeight F n ν (d * m)
  let D : ℝ := ((d : ℝ) + 1) ^ d + 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨C * D, mul_nonneg hC hD, p, hpdeg, fun m g => ?_⟩
  by_cases hg : g ∈ compactSupportSet f
  · let δ := C / ((m : ℝ) + 1) ^ (q + d)
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    let w := compactCoordinatePolynomial F n (p m)
    let Qg := Q m (matrixCoordinate g)
    let v := compactCoordinatePolynomial F n Qg
    have hv (k : K) : ‖f.val.val (k.val⁻¹ * g) - v k‖ ≤ δ := by
      have h := herror m (matrixCoordinate g) ⟨g, hg, rfl⟩ (e (compactMatrix F n k)) (hbox k)
      have he : profile (e (compactMatrix F n k), matrixCoordinate g) = f.val.val (k.val⁻¹ * g) := by
        dsimp [profile]
        rw [e.symm_apply_apply, zeroExtendedKernel_compactTranslate]
      rw [he] at h
      have hvk : v k = (Q m (matrixCoordinate g)).eval
          (fun i => (e (compactMatrix F n k) i : ℂ)) := by
        dsimp only [v, Qg]
        rw [compactCoordinatePolynomial_apply]
        rfl
      rw [hvk]
      exact h
    have hv₁ : ‖f.val.val g - v 1‖ ≤ δ := by simpa using hv 1
    have hI (u : C(K, ℂ)) : Integrable (fun k => w k * u k) ν :=
      (w.continuous.mul u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let f_g : C(K, ℂ) := ⟨fun k => f.val.val (k.val⁻¹ * g),
      (Langlands.Global.ArchimedeanGL.continuous F n f.val).comp
        ((continuous_inv.comp continuous_subtype_val).mul continuous_const)⟩
    have hrep : ∫ k, w k * v k ∂ν = v 1 :=
      hrepro m Qg (by simpa only [Qg, Fintype.card_fin, d] using hdeg m (matrixCoordinate g))
    have he : compactLeftAverage ν f w g - v 1 =
        ∫ k, w k * (f_g k - v k) ∂ν := by
      simp only [mul_sub]
      rw [integral_sub (hI f_g) (hI v), hrep]
      rfl
    have hE : ‖compactLeftAverage ν f w g - v 1‖ ≤
        (((((d * m : ℕ) : ℝ) + 1) ^ d) + 1) * δ := by
      rw [he]
      have hwi : Integrable (fun k => ‖w k‖) ν := w.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      calc
        ‖∫ k, w k * (f_g k - v k) ∂ν‖ ≤ ∫ k, ‖w k‖ * δ ∂ν := by
          exact norm_integral_le_of_norm_le (hwi.mul_const δ) (Eventually.of_forall fun k => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hv k) (norm_nonneg _))
        _ = (∫ k, ‖w k‖ ∂ν) * δ := integral_mul_const _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpnorm m) hδ
    have hd : ((((d * m : ℕ) : ℝ) + 1) ^ d) + 2 ≤ D * ((m : ℝ) + 1) ^ d := by
      have hle : (((d * m : ℕ) : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((m : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) m]
      have hpow := pow_le_pow_left₀ (by positivity) hle d
      rw [mul_pow] at hpow
      have hm : 1 ≤ ((m : ℝ) + 1) ^ d := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m))
      dsimp [D]
      nlinarith
    have hsum : f.val.val g - compactLeftAverage ν f w g =
        (f.val.val g - v 1) - (compactLeftAverage ν f w g - v 1) := by ring
    change ‖f.val.val g - compactLeftAverage ν f w g‖ ≤ _
    rw [hsum]
    refine (norm_sub_le _ _).trans ?_
    calc
      ‖f.val.val g - v 1‖ + ‖compactLeftAverage ν f w g - v 1‖ ≤
          δ + (((((d * m : ℕ) : ℝ) + 1) ^ d) + 1) * δ := add_le_add hv₁ hE
      _ = (((((d * m : ℕ) : ℝ) + 1) ^ d) + 2) * δ := by ring
      _ ≤ (D * ((m : ℝ) + 1) ^ d) * δ := mul_le_mul_of_nonneg_right hd hδ
      _ = _ := by dsimp [δ]; rw [pow_add]; field_simp
  · rw [compactLeftAverage_zero_outside ν f _ hg]
    have hf : f.val.val g = 0 := by simpa using test_eq_zero_outside f hg 1
    rw [hf, sub_zero, norm_zero]
    positivity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace (InfiniteAdelicGL F n)] [hμB : BorelSpace (InfiniteAdelicGL F n)]
  (μ : Measure (InfiniteAdelicGL F n)) [hμ : μ.IsHaarMeasure]
  (π : InfiniteAdelicGL F n →* (E →L[ℂ] E)) (hπ : IsUnitaryRepresentation π)

/-- The real-coordinate approximation theorem gives rapid operator-norm compact
polynomial approximation of every integrated smooth compact kernel. -/
theorem hasRapidCompactPolynomialApproximation
    (hApprox : SmoothCoordinatePolynomialApproximationStatement.{0, uF})
    (f : SmoothCompactKernel F n) : HasRapidCompactPolynomialApproximation ν μ π hπ f := by
  intro q
  obtain ⟨C, hC, p, hp, hError⟩ := exists_rapid_compactLeftAverages ν hApprox f q
  let S := compactSupportSet f
  have hS : IsCompact S := compact_compactSupportSet f
  have hμS : 0 ≤ μ.real S := ENNReal.toReal_nonneg
  refine ⟨C * μ.real S, mul_nonneg hC hμS, Module.finrank ℝ A, p, hp, fun m => ?_⟩
  let w := compactCoordinatePolynomial F n (p m)
  let v := compactLeftAverage ν f w
  have hfπ (x : E) : Continuous (fun g => π g x) := hπ.1.comp (continuous_id.prodMk continuous_const)
  have hf := Langlands.Global.ArchimedeanGL.continuous F n f.val
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hA : (integratedKernel μ π hπ f -
      (compactPolynomialAverage ν π hπ.1 (p m)).comp (integratedKernel μ π hπ f)) x =
        ∫ g, (f.val.val g - v g) • π g x ∂μ := by
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      compactPolynomialAverage_integratedKernel_apply ν μ π hπ f (p m) x,
      integratedKernel_isIntegratedOperator μ π hπ f x]
    simp only [sub_smul]
    exact (integral_sub
      ((hf.smul (hfπ x)).integrable_of_hasCompactSupport (f.property.smul_right))
      (((continuous_compactLeftAverage ν f w).smul (hfπ x)).integrable_of_hasCompactSupport
        ((compactLeftAverage_hasCompactSupport ν f w).smul_right))).symm
  rw [hA]
  have hzero (g : G) (hg : g ∉ S) : (f.val.val g - v g) • π g x = 0 := by
    have hfg : f.val.val g = 0 := by simpa using test_eq_zero_outside f hg 1
    simp only [v, compactLeftAverage_zero_outside ν f _ hg, hfg, sub_self, zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hnorm (g : G) : ‖π g x‖ = ‖x‖ :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ.2 g) x
  calc
    ‖∫ g in S, (f.val.val g - v g) • π g x ∂μ‖ ≤
        (C / ((m : ℝ) + 1) ^ q * ‖x‖) * μ.real S := by
      exact norm_setIntegral_le_of_norm_le_const_ae (hS.measure_lt_top)
        (Eventually.of_forall fun g => by
          rw [norm_smul, hnorm]
          exact mul_le_mul_of_nonneg_right (hError m g) (norm_nonneg _))
    _ = _ := by ring

end Approximation

end Langlands.TraceFormula.ArchimedeanUnitary
