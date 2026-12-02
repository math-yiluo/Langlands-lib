import Langlands.TraceFormula.AbstractSimpleWeightedStatement
import Langlands.TraceFormula.TwistedKernelOperator
import Langlands.Analysis.TraceClassKernelDiagonalProof
import Langlands.Analysis.Local.QuotientInStages
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Proof of the abstract simple trace formula weighted by a character

The kernel of `R(f) ∘ M_ω` is `K(q, q') * ωΓ(q')`. Brislawn's diagonal trace theorem identifies
its trace with the integral of `K(q, q) * ωΓ(q)`. For each representative `δ`, a normalizing
function for `Γ ∩ C_δ` gives an integrable function on `G` whose average over `Γ` is the weighted
class sum. Two applications of Weil integration evaluate its integral through `C_δ \ G` and
`(Γ ∩ C_δ) \ C_δ`. The character integral on the latter quotient is the volume when `ω` is
trivial on `C_δ` and is zero otherwise.

See the paired page for the proof and its relation to Getz–Hahn, Theorem 18.2.5 and Lemma 17.8.5,
Henniart–Herb, Lemma 7.3, and Brislawn, Corollary 3.2.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported ENNReal NNReal ProbabilityTheory

universe uG

section Analysis

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private theorem operatorTrace_weighted_eq_integral
    (μG : Measure G) [μG.IsHaarMeasure] (Γ : Subgroup G) [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    (ν : Measure (LeftQuotient Γ)) (hν : IsCompatible Γ μG Measure.count ν)
    (ω : G →* Circle) (hω : Continuous ω)
    (ωΓ : LeftQuotient Γ → ℂ) (hωΓ : ∀ x : G, ωΓ (Quotient.mk _ x) = (ω x : ℂ))
    (M : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hM : ∀ φ : Lp ℂ 2 ν, (M φ : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => ωΓ q * φ q)
    (π : G →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν))
    (hπnorm : ∀ (g : G) (φ : Lp ℂ 2 ν), ‖π g φ‖ = ‖φ‖)
    (hπmeas : ∀ φ : Lp ℂ 2 ν, AEStronglyMeasurable (fun g => π g φ) μG)
    (hπ : ∀ (g : G) (φ : Lp ℂ 2 ν),
      (π g φ : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => φ (rightTranslate Γ g q))
    (f : C_c(G, ℂ))
    (htc : IsTraceClass ((Langlands.Analysis.integratedIsometricAction μG π hπnorm hπmeas f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).comp M)) :
    operatorTrace ((Langlands.Analysis.integratedIsometricAction μG π hπnorm hπmeas f
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).comp M) =
      ∫ q, twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f q * ωΓ q ∂ν := by
  have : ν.Regular := hν.regular
  have : LocallyCompactSpace (LeftQuotient Γ) := leftQuotient_locallyCompactSpace Γ
  have hq := leftQuotient_isOpenQuotientMap Γ
  have : SecondCountableTopology (LeftQuotient Γ) :=
    TopologicalSpace.Quotient.secondCountableTopology hq.isOpenMap
  have hwc : Continuous ωΓ := hq.isQuotientMap.continuous_iff.mpr (by
    change Continuous (fun x : G => ωΓ (Quotient.mk _ x))
    simp_rw [hωΓ]
    exact continuous_subtype_val.comp hω)
  have hnorm (q : LeftQuotient Γ) : ‖ωΓ q‖ = 1 := by
    induction q using Quotient.inductionOn with
    | h x => rw [hωΓ, Circle.norm_coe]
  let θ : G ≃ₜ* G := ContinuousMulEquiv.refl G
  have hθΓ (x : G) : θ x ∈ Γ ↔ x ∈ Γ := Iff.rfl
  have hθid : (⇑(quotientAutomorphism Γ θ hθΓ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => rfl
  have hθν : MeasurePreserving (quotientAutomorphism Γ θ hθΓ).symm ν ν := by
    rw [hθid]
    exact MeasurePreserving.id _
  have htwist : twistOperator Γ θ hθΓ ν hθν = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun v => Lp.ext ?_
    simpa only [ContinuousLinearMap.id_apply, hθid, id_eq] using
      twistOperator_coeFn Γ θ hθΓ ν hθν v
  let K := twistedQuotientKernel Γ θ (fun γ hγ => (hθΓ γ).2 hγ) (f : G → ℂ)
  let W : LeftQuotient Γ → LeftQuotient Γ → ℂ := fun q q' => K q q' * ωΓ q'
  have hW : Continuous (Function.uncurry W) :=
    (continuous_uncurry_twistedQuotientKernel Γ θ θ.continuous
      (fun γ hγ => (hθΓ γ).2 hγ) f).mul (hwc.comp continuous_snd)
  have hrow (q : LeftQuotient Γ) : MemLp (W q) 2 ν := by
    apply (memLp_twistedQuotientKernel_row Γ ν θ hθΓ f q 2).of_le
    · exact (hW.comp (continuous_const.prodMk continuous_id :
        Continuous fun q' : LeftQuotient Γ => (q, q'))).aestronglyMeasurable
    · exact ae_of_all _ fun q' => by simp [W, hnorm, K]
  let T := (Langlands.Analysis.integratedIsometricAction μG π hπnorm hπmeas f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).comp M
  have hTK (φ : Lp ℂ 2 ν) :
      (T φ : LeftQuotient Γ → ℂ) =ᵐ[ν] fun q => ∫ q', W q q' * φ q' ∂ν := by
    have h := twistedKernelOperator_ae_eq μG Γ ν hν θ hθΓ hθν π hπnorm hπmeas hπ f (M φ)
    rw [htwist, ContinuousLinearMap.comp_id] at h
    refine h.trans (ae_of_all _ fun q => integral_congr_ae ?_)
    filter_upwards [hM φ] with q' hq'
    change K q q' * (M φ : LeftQuotient Γ → ℂ) q' = (K q q' * ωΓ q') * φ q'
    rw [hq', mul_assoc]
  have hW₂ := memLp_uncurry_of_isHilbertSchmidt T (traceClassHilbertSchmidt _ _ htc) W
    hW.aestronglyMeasurable (ae_of_all _ hrow) hTK
  change operatorTrace T = _
  rw [(traceClassContinuousKernelDiagonal (LeftQuotient Γ) ν T W htc hW₂ hTK
    (ae_of_all _ fun _ => hW.continuousAt)).2]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- Weil's formula for an integrable function, with integrability on almost every coset. -/
private theorem quotientAverage_integral_of_integrable
    {H : Subgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
    {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
    {ν : Measure (LeftQuotient H)} (hν : IsCompatible H μG μH ν)
    {F : G → ℂ} (hFm : Measurable F) (hF : Integrable F μG) :
    (∀ᵐ q ∂ν, ∀ x : G, leftQuotientMap H x = q →
      Integrable (fun h : H => F (h.val * x)) μH) ∧
      Integrable (quotientAverage H μH F) ν ∧
      (∫ x, F x ∂μG) = ∫ q, quotientAverage H μH F q ∂ν := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let κ := orbitKernel H hH μH
  have hcomp : Integrable F ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit ν) ()) := by
    rw [← Measure.comp_eq_comp_const_apply, orbitKernel_comp H hH μH μG ν hν]
    exact hF
  have hqavg (q : LeftQuotient H) : (∫ x, F x ∂κ q) = quotientAverage H μH F q := by
    induction q using Quotient.inductionOn with
    | h x =>
      rw [show κ (Quotient.mk _ x) = _ from orbitKernel_mk H hH μH x,
        integral_map (continuous_subtype_val.mul_const x).measurable.aemeasurable
          hFm.aestronglyMeasurable, quotientAverage_mk]
  have hae : ∀ᵐ q ∂ν, Integrable F (κ q) := by simpa using hcomp.ae_of_comp
  have hi : Integrable (fun q => ∫ x, F x ∂κ q) ν := by simpa using hcomp.integral_comp
  have he := ProbabilityTheory.Kernel.integral_comp hcomp
  rw [← Measure.comp_eq_comp_const_apply, orbitKernel_comp H hH μH μG ν hν,
    ProbabilityTheory.Kernel.const_apply] at he
  simp_rw [hqavg] at hi he
  refine ⟨?_, hi, he⟩
  filter_upwards [hae] with q hq x hx
  rw [← hx, leftQuotientMap_apply, show κ (Quotient.mk _ x) = _ from orbitKernel_mk H hH μH x,
    integrable_map_measure hFm.aestronglyMeasurable
      (continuous_subtype_val.mul_const x).measurable.aemeasurable, Function.comp_def] at hq
  exact hq

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem integral_count_eq_tsum
    {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : X → E} (hF : Integrable F Measure.count) :
    ∫ x, F x ∂Measure.count = ∑' x, F x := by
  rw [integral_countable hF]
  simp [Measure.real]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private theorem hasSum_count_normalizer (L : Subgroup G) (ρ : G → ℝ≥0)
    (hρ : IsNormalizingFunction L Measure.count (fun x => (ρ x : ℝ≥0∞))) (x : G) :
    HasSum (fun l : L => (ρ (l.val * x) : ℝ)) 1 := by
  have h := ((isNormalizingFunction_count_iff L _).1 hρ).2 x
  have hfin : (∑' l : L, (ρ (l.val * x) : ℝ≥0∞)) ≠ ⊤ := h.trans_ne ENNReal.one_ne_top
  have hs : Summable (fun l : L => (ρ (l.val * x) : ℝ)) := by
    simpa only [ENNReal.coe_toReal] using ENNReal.summable_toReal hfin
  have he := ENNReal.tsum_toReal_eq (f := fun l : L => (ρ (l.val * x) : ℝ≥0∞))
    (fun _ => ENNReal.coe_ne_top)
  rw [h, ENNReal.toReal_one] at he
  simp only [ENNReal.coe_toReal] at he
  rw [he]
  exact hs.hasSum

end Analysis

section Centralizer

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

open Classical in
/-- The normalizing function on `Γ ∩ C_δ` lets Weil integration evaluate one weighted class. -/
private theorem weighted_class_integral
    (μG : Measure G) [μG.IsHaarMeasure] (Γ : Subgroup G)
    (ω : G →* Circle) (hω : Continuous ω) (hΓω : ∀ x ∈ Γ, ω x = 1)
    (δ : G) (f : C_c(G, ℂ))
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [MeasurableSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) δ)))]
    [BorelSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) δ)))]
    (μH : Measure (twistedCentralizer (MonoidHom.id G) δ))
    [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
    (νH : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (hνH : IsCompatible (twistedCentralizer (MonoidHom.id G) δ) μG μH νH)
    (νΓH : Measure (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) δ))))
    (hνΓH : IsCompatible (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) δ)) μH
      Measure.count νΓH)
    (hfin : νΓH Set.univ ≠ ⊤)
    [DiscreteTopology (Γ ⊓ twistedCentralizer (MonoidHom.id G) δ : Subgroup G)]
    (ρ : G → ℝ≥0) (hρc : Continuous ρ)
    (hρ : IsNormalizingFunction (Γ ⊓ twistedCentralizer (MonoidHom.id G) δ)
      Measure.count (fun x => (ρ x : ℝ≥0∞)))
    (hint : Integrable (twistedOrbitFunction (MonoidHom.id G) δ f) νH) :
    let F : G → ℂ := fun x => (ρ x : ℝ) • ((ω x : ℂ) * f (x⁻¹ * δ * x))
    Integrable F μG ∧
      ∫ x, F x ∂μG =
        if hωH : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1 then
          ((νΓH Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω δ hωH νH f
        else 0 := by
  classical
  intro F
  let H := twistedCentralizer (MonoidHom.id G) δ
  let L : Subgroup G := Γ ⊓ H
  let D := Γ.subgroupOf H
  have hHc : IsClosed (H : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hD (c : H) : c ∈ D ↔ (c : G) ∈ L := ⟨fun h => ⟨h, c.2⟩, fun h => h.1⟩
  have hDis : IsDiscrete (D : Set H) := by
    have he : (D : Set H) = Subtype.val ⁻¹' (L : Set G) := Set.ext hD
    rw [he]
    exact (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology L›).preimage
      continuous_subtype_val.continuousOn Subtype.val_injective
  have : DiscreteTopology D := SetLike.isDiscrete_iff_discreteTopology.mp hDis
  have hDc : IsClosed (D : Set H) := D.isClosed_of_isDiscrete hDis
  have : SecondCountableTopology D :=
    TopologicalSpace.Subtype.secondCountableTopology (D : Set H)
  have : Countable D := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure D) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let vol := νΓH Set.univ
  have hv : vol.toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr hνΓH.nonzero, hfin⟩
  have hρH := hνΓH.isNormalizingFunction_div_measure_univ hHc
    (inf_le_right : L ≤ H) hD hfin hρ
  have hfc : Continuous (fun x : G => f (x⁻¹ * δ * x)) :=
    f.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hscaled := (hνH.integrable_descend_iff hHc hρH (fun x => f (x⁻¹ * δ * x))
    hfc.measurable (fun c x => congrArg f (twistedConj_left_mul (MonoidHom.id G) δ c x))).1 hint
  have hunweighted : Integrable (fun x => (ρ x : ℝ) • f (x⁻¹ * δ * x)) μG := by
    convert hscaled.smul vol.toReal using 1
    funext x
    change (ρ x : ℝ) • f (x⁻¹ * δ * x) =
      vol.toReal • (((ρ x : ℝ≥0∞) / vol).toReal • f (x⁻¹ * δ * x))
    rw [smul_smul, ENNReal.toReal_div, ENNReal.coe_toReal, mul_div_cancel₀ _ hv]
  have hωc : Continuous (fun x : G => (ω x : ℂ)) := continuous_subtype_val.comp hω
  have hFc : Continuous F := (NNReal.continuous_coe.comp hρc).smul (hωc.mul hfc)
  have hFi : Integrable F μG := hunweighted.mono hFc.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [F])
  let χ : LeftQuotient D → ℂ :=
    descend D (fun c : H => (ω c.val : ℂ)) (fun l c => by
      simp [hΓω l.val l.2])
  have hχ (c : H) : χ (Quotient.mk _ c) = (ω c.val : ℂ) := rfl
  have hχright (a : H) (q : LeftQuotient D) :
      χ (rightTranslate D a q) = χ q * (ω a.val : ℂ) := by
    induction q using Quotient.inductionOn with
    | h c => rw [rightTranslate_mk, hχ, hχ, Subgroup.coe_mul, map_mul, Circle.coe_mul]
  let J := ∫ q, χ q ∂νΓH
  have hwe := quotientAverage_integral_of_integrable hHc hνH hFc.measurable hFi
  have havg : ∀ᵐ q ∂νH, ∀ x : G, leftQuotientMap H x = q →
      quotientAverage H μH F q = J * ((ω x : ℂ) * f (x⁻¹ * δ * x)) := by
    filter_upwards [hwe.1] with q hq x hx
    have hxint := hq x hx
    have hinner := (quotientAverage_integral_of_integrable hDc hνΓH
      ((hFc.comp (continuous_subtype_val.mul_const x)).measurable :
        Measurable fun c : H => F (c.val * x)) hxint).2.2
    simp only [Function.comp_def] at hinner
    rw [← hx, leftQuotientMap_apply, quotientAverage_mk, hinner, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    induction p using Quotient.inductionOn with
    | h c =>
      rw [quotientAverage_mk]
      change _ = χ (Quotient.mk _ c) * _
      rw [hχ]
      let e : D ≃ L :=
        ⟨fun l => ⟨l.val.val, (hD l.val).1 l.2⟩,
          fun l => ⟨⟨l.val, l.2.2⟩, (hD ⟨l.val, l.2.2⟩).2 l.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      have hs : HasSum (fun l : D => (ρ ((e l).val * (c.val * x)) : ℝ)) 1 :=
        e.hasSum_iff.2 (hasSum_count_normalizer L ρ hρ (c.val * x))
      have hi : Integrable (fun l : D => (ρ ((e l).val * (c.val * x)) : ℝ)) Measure.count :=
        integrable_count_iff.2 (by simpa only [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          using hs.summable)
      calc
        (∫ l : D, F ((l.val * c).val * x) ∂Measure.count) =
            ∫ l : D, (ρ ((e l).val * (c.val * x)) : ℝ) •
              ((ω c.val : ℂ) * ((ω x : ℂ) * f (x⁻¹ * δ * x))) ∂Measure.count := by
            refine integral_congr_ae (ae_of_all _ fun l => ?_)
            dsimp only
            rw [show (l.val * c).val * x = l.val.val * (c.val * x) from mul_assoc _ _ _]
            dsimp only [F]
            rw [show (l.val.val * (c.val * x))⁻¹ * δ * (l.val.val * (c.val * x)) =
                x⁻¹ * δ * x from
              (twistedConj_left_mul (MonoidHom.id G) δ l.val (c.val * x)).trans
                (twistedConj_left_mul (MonoidHom.id G) δ c x)]
            simp only [map_mul, Circle.coe_mul, hΓω l.val l.2, one_mul, mul_assoc]
            rfl
        _ = _ := by
          rw [integral_smul_const, integral_count_eq_tsum hi, hs.tsum_eq, one_smul]
  refine ⟨hFi, ?_⟩
  rw [hwe.2.2]
  by_cases hw : ∀ c ∈ H, ω c = 1
  · rw [dite_eq_left hw]
    have hJ : J = (vol.toReal : ℂ) := by
      have he : χ = fun _ => 1 := by
        funext q
        induction q using Quotient.inductionOn with
        | h c => rw [hχ, hw c c.2, Circle.coe_one]
      simp [J, he, vol, Measure.real]
    rw [weightedOrbitalIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [havg] with q hq
    induction q using Quotient.inductionOn with
    | h x => rw [hq x rfl, hJ, weightedOrbitFunction_mk]
  · rw [dite_eq_right hw]
    push Not at hw
    obtain ⟨a, ha, hωa⟩ := hw
    let aH : H := ⟨a, ha⟩
    have he : J * (ω a : ℂ) = J := by
      rw [← integral_mul_const]
      have htranslate : (∫ q, χ (rightTranslate D aH q) ∂νΓH) = J :=
        (hνΓH.right_invariant aH).integral_comp
          (rightTranslate D aH).toMeasurableEquiv.measurableEmbedding χ
      simpa only [hχright] using htranslate
    have hJ : J = 0 := by
      have hz : J * ((ω a : ℂ) - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
      exact (mul_eq_zero.mp hz).resolve_right
        (sub_ne_zero.mpr fun h => hωa (Circle.coe_eq_one.mp h))
    rw [← integral_zero (α := LeftQuotient H) (μ := νH) (G := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [havg] with q hq
    induction q using Quotient.inductionOn with
    | h x => rw [hq x rfl, hJ, zero_mul]

end Centralizer

section Unfolding

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
/-- Periodizing the normalized test for one class gives its contribution to the diagonal. -/
private theorem quotientAverage_weighted_class
    (Γ : Subgroup G) [Countable Γ] (δ : Γ)
    (ω : G →* Circle) (hΓω : ∀ x ∈ Γ, ω x = 1) (f : C_c(G, ℂ))
    (ρ : G → ℝ≥0)
    (hρ : IsNormalizingFunction (Γ ⊓ twistedCentralizer (MonoidHom.id G) (δ : G))
      Measure.count (fun x => (ρ x : ℝ≥0∞)))
    (x : G) (hrow : Integrable
      (fun a : Γ => (ρ (a.val * x) : ℝ) •
        ((ω (a.val * x) : ℂ) * f ((a.val * x)⁻¹ * (δ : G) * (a.val * x)))) Measure.count) :
    quotientAverage Γ Measure.count
      (fun y => (ρ y : ℝ) • ((ω y : ℂ) * f (y⁻¹ * (δ : G) * y))) (Quotient.mk _ x) =
        ∑' c : {γ : Γ // IsTwistedConjugate Γ (MonoidHom.id G) (δ : G) (γ : G)},
          (ω x : ℂ) * f (x⁻¹ * (c.val : G) * x) := by
  let L : Subgroup G := Γ ⊓ twistedCentralizer (MonoidHom.id G) (δ : G)
  let D := {γ : Γ // IsTwistedConjugate Γ (MonoidHom.id G) (δ : G) (γ : G)}
  let cMap (a : Γ) : D := ⟨a⁻¹ * δ * a, a, a.2, rfl⟩
  have cMap_val (a : Γ) : (cMap a).val.val = a.val⁻¹ * (δ : G) * a.val := rfl
  have hcMap : Function.Surjective cMap := by
    rintro ⟨c, a, ha, hc⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hc)⟩
  obtain ⟨d, hd⟩ := hcMap.hasRightInverse
  have hd' (c : D) : (d c).val⁻¹ * (δ : G) * (d c).val = (c.val : G) :=
    congrArg (fun c : D => c.val.val) (hd c)
  have hc (c : D) (a : Γ) (ha : cMap a = c) : a.val * (d c).val⁻¹ ∈ L := by
    refine ⟨Γ.mul_mem a.2 (Γ.inv_mem (d c).2), ?_⟩
    have he : a.val⁻¹ * (δ : G) * a.val = c.val.val :=
      congrArg (fun c : D => c.val.val) ha
    change (a.val * (d c).val⁻¹)⁻¹ * (δ : G) * (a.val * (d c).val⁻¹) = δ.val
    calc
      _ = (d c).val * (a.val⁻¹ * (δ : G) * a.val) * (d c).val⁻¹ := by group
      _ = _ := by rw [he, ← hd']; group
  let e (c : D) : L ≃ (cMap ⁻¹' {c} : Set Γ) :=
    { toFun := fun l =>
        ⟨⟨l.val * (d c).val, Γ.mul_mem l.2.1 (d c).2⟩, by
          apply Subtype.ext
          apply Subtype.ext
          rw [cMap_val, ← hd']
          exact twistedConj_left_mul (MonoidHom.id G) (δ : G) ⟨l.val, l.2.2⟩ (d c).val⟩
      invFun := fun a => ⟨a.val.val * (d c).val⁻¹, hc c a.val a.2⟩
      left_inv := fun l => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (Subtype.ext (by simp)) }
  let B (a : Γ) := (ρ (a.val * x) : ℝ) •
    ((ω (a.val * x) : ℂ) * f ((a.val * x)⁻¹ * (δ : G) * (a.val * x)))
  have hB : Summable B := (integrable_count_iff.1 hrow).of_norm
  have hsum := (hB.hasSum.tsum_fiberwise cMap).tsum_eq
  rw [quotientAverage_mk, integral_count_eq_tsum hrow, ← hsum]
  refine tsum_congr fun c => ?_
  rw [← (e c).tsum_eq (fun a : (cMap ⁻¹' {c} : Set Γ) => B a.val)]
  have hterms (l : L) :
      ((e c l).val.val * x)⁻¹ * (δ : G) * ((e c l).val.val * x) =
        x⁻¹ * c.val.val * x := by
    calc
      _ = x⁻¹ * ((e c l).val.val⁻¹ * (δ : G) * (e c l).val.val) * x := by group
      _ = _ := by
        have he : cMap (e c l).val = c := (e c l).2
        rw [← cMap_val, he]
  calc
    (∑' l : L, B (e c l).val) =
        ∑' l : L, (ρ (l.val * ((d c).val * x)) : ℝ) •
          ((ω x : ℂ) * f (x⁻¹ * c.val.val * x)) := by
      refine tsum_congr fun l => ?_
      dsimp only [B]
      rw [hterms l, map_mul, hΓω _ (e c l).val.2, one_mul]
      change (ρ ((l.val * (d c).val) * x) : ℝ) • _ = _
      rw [mul_assoc l.val (d c).val x]
    _ = _ := by
      have h := hasSum_count_normalizer L ρ hρ ((d c).val * x)
      simpa only [one_smul] using (h.smul_const ((ω x : ℂ) *
        f (x⁻¹ * c.val.val * x))).tsum_eq

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem class_sum_eq_kernel
    (Γ : Subgroup G) [DiscreteTopology Γ] (n : ℕ) (r : Fin n → Γ) (f : C_c(G, ℂ))
    (hr : ∀ i j, IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) (r j : G) → i = j)
    (hcover : ∀ γ ∈ Γ, (∃ x : G, f (x⁻¹ * γ * x) ≠ 0) →
      ∃ i, IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) γ)
    (x : G) :
    (∑ i, ∑' c : {γ : Γ // IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) (γ : G)},
      f (x⁻¹ * (c.val : G) * x)) = twistedKernel Γ (MonoidHom.id G) f x x := by
  let D (i : Fin n) := {γ : Γ // IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) (γ : G)}
  let e : (Σ i, D i) → Γ := fun c => c.2.val
  have he : Function.Injective e := by
    rintro ⟨i, c⟩ ⟨j, c'⟩ heq
    change c.val = c'.val at heq
    obtain ⟨a, ha, haeq⟩ := c.2
    obtain ⟨b, hb, hbeq⟩ := c'.2
    simp only [MonoidHom.id_apply] at haeq hbeq
    have hij := hr i j ⟨a * b⁻¹, Γ.mul_mem ha (Γ.inv_mem hb), by
      change (a * b⁻¹)⁻¹ * (r i : G) * (a * b⁻¹) = (r j : G)
      calc
        _ = b * (a⁻¹ * (r i : G) * a) * b⁻¹ := by group
        _ = _ := by rw [haeq, congrArg Subtype.val heq, ← hbeq]; group⟩
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext heq)
  have hz : ∀ c ∉ Set.range e, f (x⁻¹ * (c : G) * x) = 0 := by
    intro c hc
    by_contra hf
    obtain ⟨i, hi⟩ := hcover c c.2 ⟨x, hf⟩
    exact hc ⟨⟨i, c, hi⟩, rfl⟩
  have hf : Summable (fun c : Γ => f (x⁻¹ * (c : G) * x)) := summable_of_hasFiniteSupport
    (hasFiniteSupport_twistedKernel_terms Γ (MonoidHom.id G) continuous_id f x x)
  have hs := (he.hasSum_iff hz).2 hf.hasSum
  have hsub (i : Fin n) : Summable (fun c : D i => f (x⁻¹ * (c.val : G) * x)) :=
    hf.subtype _
  exact ((hs.sigma fun i => (hsub i).hasSum).unique (hasSum_fintype _)).symm

end Unfolding

/-- The trace of `R(f) ∘ M_ω` is the weighted sum of the orbital integrals of the classes whose
centralizers lie in the kernel of `ω`. -/
theorem abstractSimpleWeightedTraceFormula : AbstractSimpleWeightedTraceFormulaStatement.{uG} := by
  classical
  intro G _ _ _ _ _ _ _ _ μG _ _ Γ _ _ _ ν hν ω hω hΓω ωΓ hωΓ M hM π hπnorm hπmeas hπ f htc
    _hsupp n r hr hcover _ _ _ _ μC _ _ _ νC νΓC hνC hνΓC hfin hint
  rw [operatorTrace_weighted_eq_integral μG Γ ν hν ω hω ωΓ hωΓ M hM π hπnorm hπmeas hπ f htc]
  have hΓc : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have : SecondCountableTopology Γ :=
    TopologicalSpace.Subtype.secondCountableTopology (Γ : Set G)
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let L (i : Fin n) : Subgroup G := Γ ⊓ twistedCentralizer (MonoidHom.id G) (r i : G)
  let (i : Fin n) : DiscreteTopology (L i) :=
    SetLike.isDiscrete_iff_discreteTopology.mp
      ((SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›).mono inf_le_left)
  let (i : Fin n) : IsFiniteMeasureOnCompacts (Measure.count : Measure (L i)) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let (i : Fin n) : (Measure.count : Measure (L i)).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  choose ρ hρc hρ _hρsupp using fun i : Fin n =>
    exists_continuous_isNormalizingFunction (L i) Subgroup.isClosed_of_discreteTopology Measure.count
  let F (i : Fin n) (x : G) : ℂ := (ρ i x : ℝ) • ((ω x : ℂ) * f (x⁻¹ * (r i : G) * x))
  have hFc (i : Fin n) : Continuous (F i) :=
    (NNReal.continuous_coe.comp (hρc i)).smul
      ((continuous_subtype_val.comp hω).mul
        (f.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)))
  have hterm (i : Fin n) :=
    weighted_class_integral μG Γ ω hω hΓω (r i : G) f (μC i) (νC i) (hνC i)
      (νΓC i) (hνΓC i) (hfin i) (ρ i) (hρc i) (hρ i) (hint i)
  let A (i : Fin n) := quotientAverage Γ Measure.count (F i)
  have hA (i : Fin n) := quotientAverage_integral_of_integrable hΓc hν
    (hFc i).measurable (show Integrable (F i) μG from (hterm i).1)
  calc
    (∫ q, twistedKernelDiagonal Γ (MonoidHom.id G) (fun _ h => h) f q * ωΓ q ∂ν) =
        ∫ q, ∑ i, A i q ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 (fun i => (hA i).1)] with q hq
      induction q using Quotient.inductionOn with
      | h x =>
        rw [hωΓ]
        change twistedKernel Γ (MonoidHom.id G) f x x * (ω x : ℂ) = ∑ i, A i (Quotient.mk _ x)
        symm
        calc
          (∑ i, A i (Quotient.mk _ x)) =
              ∑ i, (ω x : ℂ) *
                ∑' c : {γ : Γ // IsTwistedConjugate Γ (MonoidHom.id G) (r i : G) (γ : G)},
                  f (x⁻¹ * (c.val : G) * x) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simpa only [tsum_mul_left] using
              quotientAverage_weighted_class Γ (r i) ω hΓω f (ρ i) (hρ i) x (hq i x rfl)
          _ = _ := by
            rw [← Finset.mul_sum, class_sum_eq_kernel Γ n r f hr hcover x, mul_comm]
    _ = ∑ i, ∫ q, A i q ∂ν := integral_finsetSum _ fun i _ => (hA i).2.1
    _ = _ := Finset.sum_congr rfl fun i _ => (hA i).2.2.symm.trans (hterm i).2

end Langlands.TraceFormula
