import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoExpansionUnique

/-! # Recovering the signed volume distribution from the truncated kernel -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- An affine expansion with an error tending to zero can be evaluated half a step
below the origin by a fixed linear combination of three samples on the ray. -/
theorem tendsto_halfStep {Λ : AddSubgroup ℝ} (y : Λ) (hy : 0 < (y : ℝ))
    {K : Λ → ℂ} {a b : ℂ}
    (h : Tendsto (fun T => K T - (affineWeight Λ a b).eval T) (regionFilter Λ root 1) (𝓝 0)) :
    Tendsto (fun n : ℕ => 2 * K (n • y) - (K (n • (2 • y)) + K (y + n • (2 • y))) / 2)
      atTop (𝓝 (b - a * (y : ℝ) / 2)) := by
  have hp : 0 < ((2 • y : Λ) : ℝ) := by
    rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
    positivity
  have he := ((h.comp (tendsto_upperRay 0 y hy)).const_mul 2).sub
    (((h.comp (tendsto_upperRay 0 (2 • y) hp)).add
      (h.comp (tendsto_upperRay y (2 • y) hp))).div_const 2)
  have he' := he.add_const (b - a * (y : ℝ) / 2)
  rw [mul_zero, add_zero, zero_div, sub_zero, zero_add] at he'
  refine he'.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, affineWeight_eval, AddSubgroup.coe_add,
    AddSubgroup.coe_nsmul, nsmul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, Nat.cast_ofNat, Complex.ofReal_ofNat]
  ring

namespace Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "D" => diagonal F × Q × Q
local notation "P" => π.ProductSchwartz ζ
local notation "S" => π.SphericalProduct ζ

/-- The full affine main term of the preliminary truncated kernel. -/
def kernelExpansion (f : P) : ExpPolynomial (lattice F) :=
  affineWeight _ (π.productOrbitalIntegral dg dt ht dq hw f / (π.step : ℂ))
    (π.productConstant dg dt ht dq hw f)

theorem tendsto_productError (f : P) :
    Tendsto (fun T => π.productError dg dt ht dq hw T f) (regionFilter (lattice F) root 1)
      (𝓝 0) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  simp_rw [productError_apply]
  exact (integral_torusError_tendsto dt ht π.step_pos π.generates (p := fun z : D => z.2)
    continuous_snd ((π.continuousDensity_productSplit dg dt ht dq hw).integrable f)
    ((π.continuousDensity_productVolume dg dt ht dq hw).integrable f)).2

theorem tendsto_sub_kernelExpansion (f : P) :
    Tendsto (fun T : lattice F => π.productTruncatedKernel dg f T -
      (π.kernelExpansion dg dt ht dq hw f).eval T) (regionFilter (lattice F) root 1) (𝓝 0) := by
  have he := ((π.tendsto_productEllipticCutoff dg dt ht f).sub_const
    (π.productEllipticIntegral dg dt ht f)).add ((π.tendsto_productError dg dt ht dq hw f).div_const 2)
  rw [sub_self, zero_div, zero_add] at he
  refine he.congr' ?_
  rw [EventuallyEq, regionFilter, eventually_inf_principal]
  refine Eventually.of_forall fun T hT => ?_
  have hn : ‖(T : ℝ)‖ ≤ 2 * (T : ℝ) := by simpa [root] using hT ()
  have ht' : 0 ≤ (T : ℝ) := by linarith [norm_nonneg (T : ℝ)]
  rw [π.productTruncatedKernel_eq_unfolded dg dt ht dq hw]
  simp only [kernelExpansion, affineWeight_eval, productUnfolded, productSplitCutoff,
    productConstant, productDistribution, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, abs_of_nonneg ht']
  ring

/-- No other finite-order exponential polynomial approximates the kernel on this chamber. -/
theorem eq_kernelExpansion_iff (f : P) (E : ExpPolynomial (lattice F))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    E = π.kernelExpansion dg dt ht dq hw f ↔
    Tendsto (fun T : lattice F => π.productTruncatedKernel dg f T - E.eval T)
      (regionFilter (lattice F) root δ) (𝓝 0) := by
  rw [regionFilter_eq_one _ hδ hδ']
  have he := π.tendsto_sub_kernelExpansion dg dt ht dq hw f
  obtain ⟨y, hy⟩ := exists_pos_lattice F
  exact ⟨fun h => h.symm ▸ he, fun h => expPolynomial_unique y hy h he⟩

/-- The primitive positive logarithmic parameter. -/
def latticeStep : lattice F :=
  ⟨π.step, by rw [π.generates]; exact AddSubgroup.mem_zmultiples _⟩

/-- Linear combination of three diagonal kernel integrals at lattice indices
`n`, `2n`, `2n + 1`. Only the group measure occurs. -/
def regularizedKernel (h : S) (n : ℕ) : ℂ :=
  let K : lattice F → ℂ := fun T => π.productTruncatedKernel dg (π.sphericalProductEquiv h) T
  let y := π.latticeStep
  2 * K (n • y) - (K (n • (2 • y)) + K (y + n • (2 • y))) / 2

theorem tendsto_regularizedKernel (h : S) :
    Tendsto (π.regularizedKernel dg h) atTop (𝓝 (π.sphericalDistribution dg dt ht dq hw h)) := by
  let f := π.sphericalProductEquiv h
  have he := tendsto_halfStep π.latticeStep π.step_pos (K := fun T => π.productTruncatedKernel dg f T)
    (a := π.productOrbitalIntegral dg dt ht dq hw f / (π.step : ℂ))
    (b := π.productConstant dg dt ht dq hw f) (π.tendsto_sub_kernelExpansion dg dt ht dq hw f)
  have hp : (π.step : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr π.step_pos.ne'
  rw [show (π.latticeStep : ℝ) = π.step from rfl, div_mul_cancel₀ _ hp] at he
  suffices hh : π.productConstant dg dt ht dq hw f - π.productOrbitalIntegral dg dt ht dq hw f / 2 =
      π.sphericalDistribution dg dt ht dq hw h by rwa [hh] at he
  change _ = π.productDistribution dg dt ht dq hw f
  simp only [productConstant, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The limit of regularized truncations on the two-copy spherical Schwartz space. -/
def kernelLimit (h : S) : ℂ := limUnder atTop (π.regularizedKernel dg h)

include ht hw in
theorem kernelLimit_eq (h : S) :
    π.kernelLimit dg h = π.sphericalDistribution dg dt ht dq hw h :=
  (π.tendsto_regularizedKernel dg dt ht dq hw h).limUnder_eq

/-- The signed volume distribution built from the group measure and the kernel alone. -/
def kernelDistribution : S →L[ℂ] ℂ where
  toFun := π.kernelLimit dg
  map_add' := by
    obtain ⟨dt, hdt, ht, dq, hw⟩ := exists_normalized_weil dg
    intro f g
    simp only [π.kernelLimit_eq dg dt ht dq hw, map_add]
  map_smul' := by
    obtain ⟨dt, hdt, ht, dq, hw⟩ := exists_normalized_weil dg
    intro a f
    simp only [π.kernelLimit_eq dg dt ht dq hw, map_smul, RingHom.id_apply]
  cont := by
    obtain ⟨dt, hdt, ht, dq, hw⟩ := exists_normalized_weil dg
    exact (funext (π.kernelLimit_eq (ζ := ζ) dg dt ht dq hw)).symm ▸
      (π.sphericalDistribution (ζ := ζ) dg dt ht dq hw).continuous

theorem kernelDistribution_eq :
    π.kernelDistribution (ζ := ζ) dg = π.sphericalDistribution dg dt ht dq hw :=
  ContinuousLinearMap.ext (π.kernelLimit_eq dg dt ht dq hw)

theorem tendsto_kernelDistribution (h : S) :
    Tendsto (π.regularizedKernel dg h) atTop (𝓝 (π.kernelDistribution dg h)) := by
  obtain ⟨dt, hdt, ht, dq, hw⟩ := exists_normalized_weil dg
  rw [π.kernelDistribution_eq dg dt ht dq hw]
  exact π.tendsto_regularizedKernel dg dt ht dq hw h

include ht hw in
theorem kernelDistribution_tensor (f g : π.SphericalSchwartz ζ) :
    π.kernelDistribution dg (π.sphericalTensor f g) =
      volumeGeometricSide F (ENNReal.ofReal (π.step)⁻¹ • volume) dg dt dq f g := by
  rw [π.kernelDistribution_eq dg dt ht dq hw, sphericalDistribution_tensor]

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
