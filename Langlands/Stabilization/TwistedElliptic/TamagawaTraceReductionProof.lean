import Langlands.Stabilization.TwistedElliptic.TamagawaTraceTests
import Langlands.Stabilization.TwistedElliptic.RationalGaugeRectangle
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.NumberFieldHassePrincipleProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormExistenceProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelIndex
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.Global.Factors.HeckeEulerProduct

/-! # Recovering the absolute gauge volume by simple trace tests -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  {d : ℕ}

private theorem additiveUnitMass_positive (K : Type u) [NontriviallyNormedField K]
    [ProperSpace K] (d : ℕ) : 0 < additiveUnitMass K d := by
  let := borel (Fin d → K)
  let : BorelSpace (Fin d → K) := ⟨rfl⟩
  exact mass_pos_of_compact_nhds Measure.addHaar (isCompact_closedBall _ _)
    (Metric.closedBall_mem_nhds _ zero_lt_one)

private theorem gaugeUnitMass_positive (d : ℕ) (p : Place F) : 0 < gaugeUnitMass d p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    let := (ChartField.infinitePlace w).1
    exact additiveUnitMass_positive w.Completion d
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    let := (ChartField.finitePlace v).1
    exact additiveUnitMass_positive (FiniteCompletion F v) d

private theorem unitBallCovolume_positive (F : Type u) [Field F] [NumberField F] :
    0 < unitBallCovolume F := by
  have hn : (NumberField.discr F : ℝ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero F
  unfold unitBallCovolume
  exact div_pos (Real.sqrt_pos.2 (abs_pos.2 hn)) (by positivity)

/-- Absolute convergence of the logarithms includes the exceptional places. -/
theorem GaugeLevel.exists_positive_product (a : GaugeLevel A d) (hA : IsSemisimple A)
    (hest : SemisimpleGaugeEstimateStatement.{u}) :
    ∃ L : ℝ, 0 < L ∧ HasProd a.localFactor L := by
  have hpos (p : Place F) : 0 < a.localFactor p :=
    div_pos (a.sliceMass_pos p) (gaugeUnitMass_positive _ _)
  obtain ⟨C, _, hC⟩ := hest a hA
  have hs : Summable fun p => a.localFactor p - 1 := by
    apply Summable.sum
    · exact Summable.of_finite
    refine ((HeckeEulerProduct.summable_absNorm_rpow (K := F) (by norm_num : (1 : ℝ) < 2)).mul_left
      C).of_norm_bounded_eventually ?_
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hC
  have hlog : Summable fun p => Real.log (a.localFactor p) := by
    simpa only [add_sub_cancel] using Real.summable_log_one_add_of_summable hs
  exact ⟨_, Real.exp_pos _, Real.hasProd_of_hasSum_log hpos hlog.hasSum⟩

private theorem scale_covolume [IsAffine A.X.left] {m : AdelicMeasure A} {t : ℝ} (h : IsCovolume m t)
    {k : ℝ≥0} (hk : 0 < k) : IsCovolume (k • m) ((k : ℝ) * t) := by
  have := h.1
  obtain ⟨D, hD⟩ := h.2.2.2.2.1
  have h₁ : k • m ≪ m := by
    exact Measure.AbsolutelyContinuous.mk fun s _ hs => by rw [Measure.smul_apply, hs, smul_zero]
  have h₂ : m ≪ k • m := by
    exact Measure.AbsolutelyContinuous.mk fun s _ hs => by
      rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at hs
      exact (mul_eq_zero.mp hs).resolve_left (ENNReal.coe_ne_zero.mpr hk.ne')
  refine ⟨Measure.IsHaarMeasure.nnreal_smul _ hk.ne', mul_pos (NNReal.coe_pos.mpr hk) h.2.1,
    h.2.2.1, h.2.2.2.1, ⟨D, hD.mono h₁⟩, ?_⟩
  intro n χ hχ s hs
  rw [Measure.smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul,
    ENNReal.coe_toReal, mul_left_comm, h.2.2.2.2.2 n χ hχ s (hs.mono h₂)]

/-- Change the adelic scale alone, retaining all local data and the rectangle. -/
theorem GaugeLevel.exists_productNormalized (a : GaugeLevel A d) (hA : IsSemisimple A)
    (hest : SemisimpleGaugeEstimateStatement.{u}) : ∃ b : GaugeLevel A d, b.ProductNormalized := by
  obtain ⟨L, hL, hprod⟩ := a.exists_positive_product hA hest
  have hden := mul_pos a.mass_pos (pow_pos (unitBallCovolume_positive F) d)
  let k : ℝ≥0 := ⟨L / (((a.m.map Subtype.val) a.K).toReal * unitBallCovolume F ^ d),
    (div_pos hL hden).le⟩
  have hk : 0 < k := div_pos hL hden
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := a.haar
  have hmap : (k • a.m).map Subtype.val = k • a.m.map Subtype.val :=
    Measure.map_smul k measurable_subtype_coe.aemeasurable
  let b : GaugeLevel A d := { a with
    m := k • a.m
    haar := Measure.IsHaarMeasure.nnreal_smul _ hk.ne'
    t := (k : ℝ) * a.t
    strip := by rw [hmap]; exact scale_covolume a.strip hk }
  refine ⟨b, ?_⟩
  change HasProd a.localFactor ((((k • a.m).map Subtype.val) a.K).toReal * unitBallCovolume F ^ d)
  have hkL : (k : ℝ) * (((a.m.map Subtype.val) a.K).toReal * unitBallCovolume F ^ d) = L :=
    div_mul_cancel₀ L hden.ne'
  rw [hmap, Measure.smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul,
    ENNReal.coe_toReal, mul_assoc, hkL]
  exact hprod

attribute [local instance] gaugeKernelAdd

private theorem exists_normalized_level (hA : IsSemisimple A)
    (hest : SemisimpleGaugeEstimateStatement.{u}) : ∃ d, ∃ a : GaugeLevel A d, a.ProductNormalized := by
  have h := hA.isConnectedReductive
  have := h.isAffineHom
  have := h.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F A inferInstance inferInstance
  obtain ⟨a, _, _⟩ := exists_gaugeLevel h zero_lt_one ρ hρ (Module.finBasis F (Additive (lieKernel A F)))
  exact ⟨_, a.exists_productNormalized hA hest⟩

/-- In a semisimple group the strip is the whole group and character torsion has order one. -/
theorem GaugeLevel.domain_mass (a : GaugeLevel A d) (hA : IsSemisimple A)
    {D : Set (AdelicGroupPoints F A)} (hD : IsFundamentalDomain (rationalSubgroup F A) D
      (a.m.map Subtype.val)) : ((a.m.map Subtype.val) D).toReal = a.t := by
  have := hA.subsingleton_rationalCharacters
  have ht : Nat.card (characterTorsion A) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, inferInstance⟩
  obtain ⟨n, χ, hχ⟩ := a.strip.2.2.2.1
  have hs : logStrip χ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x i
    let φ : rationalCharacters A →+ ℝ := characterLog F A x
    change φ (χ i) ∈ Set.Ico (0 : ℝ) 1
    rw [Subsingleton.elim (χ i) 0, map_zero]
    exact ⟨le_rfl, zero_lt_one⟩
  simpa only [ht, Nat.cast_one, hs, Set.inter_univ, one_mul] using a.strip.2.2.2.2.2 n χ hχ D hD

/-! ### Separating the continuous and discrete parts of the trace -/

private theorem peak_base_mem (b x : unitInterval) :
    1 - ((x : ℝ) - b) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ : -1 ≤ (x : ℝ) - b := by linarith [x.property.1, b.property.2]
  have h₂ : (x : ℝ) - b ≤ 1 := by linarith [x.property.2, b.property.1]
  exact ⟨by nlinarith, sub_le_self _ (sq_nonneg _)⟩

private theorem peak_bound (b : unitInterval) (n : ℕ) (x : unitInterval) :
    ‖tracePeak b n x‖ ≤ 1 := by
  obtain ⟨hl, hu⟩ := peak_base_mem b x
  rw [tracePeak, Real.norm_of_nonneg (pow_nonneg hl n)]
  exact pow_le_one₀ hl hu

private theorem peak_off (b x : unitInterval) (h : x ≠ b) :
    Tendsto (fun n => tracePeak b n x) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (peak_base_mem b x).1
  exact sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr (mt Subtype.ext h)))

private theorem peak_integral (law : Measure unitInterval) [IsProbabilityMeasure law]
    [NullSingletonClass law] (b : unitInterval) :
    Tendsto (fun n => ∫ x, tracePeak b n x ∂law) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂law, Tendsto (fun n => tracePeak b n x) atTop (𝓝 ((fun _ => (0 : ℝ)) x)) :=
    (law.ae_ne b).mono fun x hx => peak_off b x hx
  have hcts (n : ℕ) : Continuous (tracePeak b n) := by unfold tracePeak; fun_prop
  simpa using tendsto_integral_of_dominated_convergence (F := tracePeak b)
    (f := fun _ => (0 : ℝ)) (fun _ => 1) (fun n => (hcts n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (peak_bound b n)) hlim

private theorem peak_series {c : ℕ → ℝ} (hc : Summable c) (s : ℕ → unitInterval)
    (b : unitInterval) :
    Tendsto (fun n => ∑' i, c i * tracePeak b n (s i)) atTop
      (𝓝 (∑' i : s ⁻¹' {b}, c i)) := by
  rw [tsum_subtype]
  refine tendsto_tsum_of_dominated_convergence hc.norm ?_ (Eventually.of_forall ?_)
  · intro i
    by_cases hi : s i = b
    · simp [hi, Set.indicator, tracePeak]
    · rw [Set.indicator_of_notMem (by simpa using hi : i ∉ s ⁻¹' {b})]
      simpa using (peak_off b (s i) hi).const_mul (c i)
  · intro n i
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (peak_bound b n (s i))

/-- A multiple of the diffuse law on the peak polynomials can equal the difference
of two discrete traces only when the multiple is zero. -/
theorem tracePeak_separation (law : Measure unitInterval) [IsProbabilityMeasure law]
    [NullSingletonClass law] {c c₀ : ℕ → ℝ} (hc : Summable c) (hc₀ : Summable c₀)
    (s s₀ : ℕ → unitInterval) {r : ℝ}
    (h : ∀ b n, r * (∫ x, tracePeak b n x ∂law) =
      (∑' i, c i * tracePeak b n (s i)) - ∑' i, c₀ i * tracePeak b n (s₀ i)) : r = 0 := by
  have hf (b : unitInterval) : (∑' i : s ⁻¹' {b}, c i) = ∑' i : s₀ ⁻¹' {b}, c₀ i := by
    have h₁ := (peak_integral law b).const_mul r
    have h₂ := (peak_series hc s b).sub (peak_series hc₀ s₀ b)
    simp only [h, mul_zero] at h₁
    exact sub_eq_zero.mp (tendsto_nhds_unique h₂ h₁)
  have heq : ∑' i, c i = ∑' i, c₀ i := by
    rw [← (hc.hasSum.tsum_fiberwise s).tsum_eq, ← (hc₀.hasSum.tsum_fiberwise s₀).tsum_eq]
    exact tsum_congr hf
  simpa [tracePeak, heq] using h 0 0

private theorem tests_expansion (a : GaugeLevel A d) (hA : IsSemisimple A)
    {law : Measure unitInterval} {D : Set (AdelicGroupPoints F A)}
    {f : unitInterval → ℕ → AdelicGroupPoints F A → ℝ} (h : a.HasTraceTests D law f) :
    ∃ (c : ℕ → ℝ) (s : ℕ → unitInterval), Summable c ∧ ∀ b n,
      (∫ x in D, traceRemainder (f b n) x ∂(a.m.map Subtype.val)) +
      a.t * (∫ x, tracePeak b n x ∂law) = ∑' i, c i * tracePeak b n (s i) := by
  obtain ⟨hD, c, s, hc, hf⟩ := h
  have hd := a.domain_mass hA hD
  have hfin := (ENNReal.toReal_pos_iff.mp (hd.symm ▸ a.strip.2.1 :
    0 < ((a.m.map Subtype.val) D).toReal)).2.ne
  refine ⟨c, s, hc, fun b n => ?_⟩
  obtain ⟨_, _, _, hi, hval, ht⟩ := hf b n
  rw [integral_add hi (integrableOn_const hfin), setIntegral_const, Measure.real,
    hd, smul_eq_mul, hval] at ht
  exact ht

/-- Equality of the volumes for the two groups carrying matched tests. -/
theorem GaugeLevel.covolume_eq_of_tests (a : GaugeLevel A d) (hA : IsSemisimple A)
    {B : GroupScheme (Spec (CommRingCat.of F))} {e : ℕ} (a₀ : GaugeLevel B e) (hB : IsSemisimple B)
    {law : Measure unitInterval} [IsProbabilityMeasure law] [NullSingletonClass law]
    {D : Set (AdelicGroupPoints F A)} {D₀ : Set (AdelicGroupPoints F B)}
    {f : unitInterval → ℕ → AdelicGroupPoints F A → ℝ}
    {f₀ : unitInterval → ℕ → AdelicGroupPoints F B → ℝ}
    (h : a.HasTraceTests D law f) (h₀ : a₀.HasTraceTests D₀ law f₀)
    (hm : ∀ b n, (∫ x in D, traceRemainder (f b n) x ∂(a.m.map Subtype.val)) =
      ∫ x in D₀, traceRemainder (f₀ b n) x ∂(a₀.m.map Subtype.val)) : a.t = a₀.t := by
  obtain ⟨c, s, hc, he⟩ := tests_expansion a hA h
  obtain ⟨c₀, s₀, hc₀, he₀⟩ := tests_expansion a₀ hB h₀
  apply sub_eq_zero.mp
  apply tracePeak_separation law hc hc₀ s s₀
  intro b n
  rw [← he, ← he₀, hm b n, add_sub_add_left_eq_sub, sub_mul]

end TraceDensity

/-- Induction on the size of a rational tangent frame, using the quasi-split
model and the number-field Hasse principle in every type. -/
theorem tamagawaTraceReduction : TamagawaTraceReductionStatement.{u} := by
  intro hest hqs htests F _ _ A hA
  have hall : ∀ (d : ℕ) {B : GroupScheme (Spec (CommRingCat.of F))} (b : GaugeLevel B d),
      IsSimplyConnected B → b.ProductNormalized → b.t = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro B b hB hb
      by_cases hsplit : IsQuasiSplit B
      · exact hqs b hB hsplit hb
      obtain ⟨Q⟩ := quasiSplitInnerFormExistence F B hB.isSemisimple.isConnectedReductive
      have hQ := Q.isSimplyConnected_model hB
      obtain ⟨e, b₀, hb₀⟩ := exists_normalized_level hQ.isSemisimple hest
      obtain ⟨law, hl, hl', D, D₀, f, f₀, ht, ht₀, hm⟩ :=
        htests numberFieldHassePrinciple b hB hsplit hb (fun c hj => ih _ hj c) Q b₀ hb₀
      exact (b.covolume_eq_of_tests hB.isSemisimple b₀ hQ.isSemisimple ht ht₀ hm).trans
        (hqs b₀ hQ Q.isQuasiSplit hb₀)
  obtain ⟨d, a, hp⟩ := exists_normalized_level hA.isSemisimple hest
  obtain ⟨D, hD⟩ := a.strip.2.2.2.2.1
  refine ⟨d, a, D, hD, ?_, hp⟩
  have hd := (a.domain_mass hA.isSemisimple hD).trans (hall d a hA hp)
  have hfin := (ENNReal.toReal_pos_iff.mp (hd.symm ▸ zero_lt_one :
    0 < ((a.m.map Subtype.val) D).toReal)).2.ne
  rw [← ENNReal.ofReal_toReal hfin, hd, ENNReal.ofReal_one]

end Langlands.Stabilization.TwistedElliptic
