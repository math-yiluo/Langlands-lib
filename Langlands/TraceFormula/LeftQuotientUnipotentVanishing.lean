import Langlands.TraceFormula.IntegrableUnipotentOrbitalVanishing

/-! # Vanishing of integrals over a centralizer quotient along a normalized unipotent subgroup

A function on the left coset space `H \ G`, integrable for a compatible quotient measure,
has integral zero when its pullback integrates to zero on every left coset of a closed
subgroup `U` normalized by `H`, provided compact sets of `G` meet `H` in compact fibres
along `U`. This is the argument of `twistedOrbitalIntegral_eq_zero_of_integrable_unipotent`
(module `Langlands.TraceFormula.IntegrableUnipotentOrbitalVanishing`) for an arbitrary
integrable function on the quotient, not only an orbital pullback. -/

noncomputable section

namespace Langlands.TraceFormula

open Filter MeasureTheory QuotientIntegration Set _root_.Topology
open scoped ENNReal Pointwise

universe uG

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem lintegral_enorm_cosetCutoff_le {H U : Subgroup G}
    (μH : Measure H) [μH.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μH] (hH : IsClosed (H : Set G))
    (hHU : ∀ C : Set G, IsCompact C → ∃ D : Set G, IsCompact D ∧
      ∀ t ∈ H, t ∈ (U : Set G) * C → t ∈ D)
    {W : Set G} (hWo : IsOpen W) (hWc : IsCompact W) (x : G) :
    ∫⁻ t : H, ‖cosetCutoff H U μH W (t.val * x)‖ₑ ∂μH ≤ 1 := by
  let S : Set H := {t : H | t.val * x ∈ (U : Set G) * W}
  have hS : MeasurableSet S := (isOpen_cosetFibre (H := H) (U := U) hWo x).measurableSet
  obtain ⟨D, hD, hSD⟩ := isCompact_cosetFibre hH hHU hWc x
  have hfin : μH S ≠ ∞ := ((measure_mono hSD).trans_lt hD.measure_lt_top).ne
  have hnonneg : 0 ≤ (μH S).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hfun : (fun t : H => ‖cosetCutoff H U μH W (t.val * x)‖ₑ) =
      S.indicator (fun _ => ENNReal.ofReal (μH S).toReal⁻¹) := by
    funext t
    by_cases ht : t ∈ S
    · have ht' : t.val * x ∈ (U : Set G) * W := ht
      rw [cosetCutoff, indicator_of_mem ht', indicator_of_mem ht, cosetMass_mul_left]
      let z : ℂ := ((μH S).toReal⁻¹ : ℝ)
      change ‖z‖ₑ = _
      calc
        ‖z‖ₑ = ENNReal.ofReal ‖z‖ := (ofReal_norm z).symm
        _ = _ := by rw [show ‖z‖ = (μH S).toReal⁻¹ from
          (Complex.norm_real _).trans (Real.norm_of_nonneg hnonneg)]
    · have ht' : t.val * x ∉ (U : Set G) * W := ht
      rw [cosetCutoff, indicator_of_notMem ht', indicator_of_notMem ht, enorm_zero]
  rw [hfun, lintegral_indicator_const hS]
  calc
    ENNReal.ofReal (μH S).toReal⁻¹ * μH S =
        ENNReal.ofReal ((μH S).toReal⁻¹ * (μH S).toReal) := by
      rw [ENNReal.ofReal_mul hnonneg, ENNReal.ofReal_toReal hfin]
    _ ≤ 1 := by
      by_cases hzero : (μH S).toReal = 0
      · simp [hzero]
      · simp [inv_mul_cancel₀ hzero]

variable [LocallyCompactSpace G] [SecondCountableTopology G]

/-- An integrable function on the left coset space `H \ G` has integral zero when
its pullback integrates to zero on every left `U`-coset. The subgroup `H` normalizes
`U`, and compact sets in `G` give bounded fibers for the centralizer cutoff. -/
theorem integral_leftQuotient_eq_zero_of_unipotent
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure H) [μH.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μH] [μH.IsOpenPosMeasure]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μG μH ν)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (U : Subgroup G) (hU : IsClosed (U : Set G)) (μU : Measure U) [μU.IsHaarMeasure]
    [μU.IsMulRightInvariant]
    (hnorm : ∀ t ∈ H, ∀ u ∈ U, t * u * t⁻¹ ∈ U)
    (hHU : ∀ C : Set G, IsCompact C → ∃ D : Set G, IsCompact D ∧
      ∀ t ∈ H, t ∈ (U : Set G) * C → t ∈ D)
    (F : LeftQuotient H → ℂ) (hFm : Measurable (F ∘ leftQuotientMap H))
    (hF : Integrable F ν) (hcusp : ∀ x : G, ∫ u : U, F (leftQuotientMap H (u.val * x)) ∂μU = 0) :
    ∫ q, F q ∂ν = 0 := by
  have := hH.locallyCompactSpace
  have : SecondCountableTopology H := IsInducing.subtypeVal.secondCountableTopology
  have := hU.locallyCompactSpace
  have : SecondCountableTopology U := IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace (LeftQuotient U) := borel _
  have : BorelSpace (LeftQuotient U) := ⟨rfl⟩
  obtain ⟨νU, hνU⟩ := compatibleMeasureExists U hU μG μU
  let W (j : ℕ) := compactCovering G j * (K : Set G)
  have hWc (j : ℕ) : IsCompact (W j) := (isCompact_compactCovering G j).mul hK
  have hWo (j : ℕ) : IsOpen (W j) := K.isOpen.mul_left
  let α (j : ℕ) := cosetCutoff H U μH (W j)
  have hα (j : ℕ) : Continuous (α j) :=
    continuous_cosetCutoff μH K (fun y k hk => mul_mem_mul_openSubgroup_iff _ K y hk)
  have hmk (t : H) (x : G) : leftQuotientMap H (t.val * x) = leftQuotientMap H x := by
    apply Quotient.sound
    change QuotientGroup.rightRel H (t.val * x) x
    rw [QuotientGroup.rightRel_apply]
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using H.inv_mem t.property
  let a (j : ℕ) (x : G) := α j x * F (leftQuotientMap H x)
  have ha (j : ℕ) : Integrable (a j) μG := by
    have hm : Measurable (a j) :=
      (hα j).measurable.mul hFm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖a j x‖ₑ ∂μG < ∞
    rw [hν.lintegral_eq_lintegral_quotientAverageENNReal hH _ hm.enorm]
    refine (lintegral_mono fun q => ?_).trans_lt hF.hasFiniteIntegral
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverageENNReal_mk]
      simp only [a, enorm_mul]
      simp only [hmk]
      simp only [leftQuotientMap_apply]
      have hmα : Measurable (fun h : H => ‖α j (h.val * x)‖ₑ) :=
        ((hα j).comp (continuous_subtype_val.mul_const x)).measurable.enorm
      rw [lintegral_mul_const _ hmα]
      exact mul_le_of_le_one_left' (lintegral_enorm_cosetCutoff_le μH hH hHU (hWo j) (hWc j) x)
  have haU (j : ℕ) (x : G) : ∫ u : U, a j (u.val * x) ∂μU = 0 := by
    have he (u : U) : a j (u.val * x) = α j x * F (leftQuotientMap H (u.val * x)) := by
      change cosetCutoff H U μH (W j) (u.val * x) * _ = cosetCutoff H U μH (W j) x * _
      rw [cosetCutoff_subgroup_mul μH hnorm (W j) x u.property]
    simp only [he, integral_const_mul, hcusp, mul_zero]
  have ha0 (j : ℕ) : ∫ x, a j x ∂μG = 0 := by
    rw [← HarishChandraSchwartz.integral_integral_out_eq hU hνU (ha j)]
    simp only [haU, integral_zero]
  let C (j : ℕ) := leftQuotientMap H '' ((U : Set G) * W j)
  have hC (j : ℕ) : MeasurableSet (C j) :=
    ((leftQuotient_isOpenQuotientMap H).isOpenMap _ (hWo j).mul_left).measurableSet
  have hmem (j : ℕ) (x : G) :
      leftQuotientMap H x ∈ C j ↔ ∃ t : H, t.val * x ∈ (U : Set G) * W j := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      have h := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy.symm)
      exact ⟨⟨y * x⁻¹, h⟩, by simpa only [inv_mul_cancel_right] using hy⟩
    · rintro ⟨t, ht⟩
      refine ⟨t.val * x, ht, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using H.inv_mem t.property
  have hcut (j : ℕ) (x : G) : (∫ h : H, a j (h.val * x) ∂μH) =
      (C j).indicator F (leftQuotientMap H x) := by
    have he (h : H) : a j (h.val * x) = α j (h.val * x) * F (leftQuotientMap H x) := by
      show α j (h.val * x) * F (leftQuotientMap H (h.val * x)) = _
      rw [hmk]
    rw [show (fun h : H => a j (h.val * x)) = _ from funext he, integral_mul_const]
    by_cases hx : leftQuotientMap H x ∈ C j
    · rw [indicator_of_mem hx, integral_cosetCutoff_of_exists μH hH hHU (hWo j) (hWc j)
        ((hmem j x).mp hx), one_mul]
    · rw [indicator_of_notMem hx, integral_cosetCutoff_of_not_exists μH (hWo j)
        (mt (hmem j x).mpr hx), zero_mul]
  have hzero (j : ℕ) : (∫ q in C j, F q ∂ν) = 0 := by
    rw [← integral_indicator (hC j), ← ha0 j,
      ← HarishChandraSchwartz.integral_integral_out_eq hH hν (ha j)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simpa only [leftQuotientMap_apply, Quotient.out_eq] using (hcut j q.out).symm
  have hmono : Monotone C := fun j k hjk =>
    image_mono (mul_subset_mul_left (mul_subset_mul_right (compactCovering_subset G hjk)))
  have hcover : ⋃ j, C j = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨j, hj⟩ := exists_mem_compactCovering q.out
    exact mem_iUnion.mpr ⟨j, q.out, ⟨1, U.one_mem, q.out,
      ⟨q.out, hj, 1, K.one_mem, mul_one _⟩, one_mul _⟩, Quotient.out_eq q⟩
  have hlim := tendsto_setIntegral_of_monotone hC hmono hF.integrableOn
  rw [hcover, setIntegral_univ] at hlim
  have hlim0 : Tendsto (fun j => ∫ q in C j, F q ∂ν) atTop (𝓝 0) := by
    simp only [hzero, tendsto_const_nhds]
  exact tendsto_nhds_unique hlim hlim0

end Langlands.TraceFormula
