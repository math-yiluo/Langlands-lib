import Langlands.TraceFormula.Local.ComponentIntegralStatement

/-!
# Integration over the rational components of a twisted centralizer: proof

For subgroups `H ≤ Z` of `G`, `fiberSum H Z φ` sums a function `φ` on `H \ G` over the fibers
of the projection `H \ G → Z \ G`, the fiber above `Z x` being parametrized by `(H ∩ Z) \ Z`
through `(H ∩ Z) a ↦ H a x` (`relativeLeftQuotientMap`). For closed subgroups of a locally
compact second countable group, with quotient measures compatible with the subgroup measures
and counting measure compatible on `(H ∩ Z) \ Z`:

* `IsCompatible.lintegral_eq_lintegral_fiberSum`: `∫⁻ f dνH = ∫⁻ fiberSum H Z f dνZ` for
  measurable `f ≥ 0`;
* `IsCompatible.eq_sum_map_relativeLeftQuotientMap`: when `(H ∩ Z) \ Z` is finite, `νH` is the
  finite sum over `q ∈ (H ∩ Z) \ Z` of the images of `ρ · dg` under `x ↦ H a_q x`, for any
  normalizing function `ρ` of `Z`;
* `IsCompatible.integrable_fiberSum_and_integral_eq`: the fiber sum of a measurable
  `νH`-integrable complex function is `νZ`-integrable, with the same integral.

`componentIntegral` proves `ComponentIntegralStatement`. All left quotients carry their Borel
σ-algebras.
-/

noncomputable section

universe u v

namespace Langlands.QuotientIntegration

open MeasureTheory
open scoped ENNReal

attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace
attribute [local instance] Endoscopy.TwistedSpace.quotientBorelSpace

variable {G : Type u} [Group G] {H Z : Subgroup G}

/-- Left multiplication by `z ∈ Z` on the representative is right multiplication by `z` on
the relative quotient `(H ∩ Z) \ Z`. -/
theorem relativeLeftQuotientMap_mul_left [TopologicalSpace G] [IsTopologicalGroup G]
    (z : Z) (x : G) (q : LeftQuotient (H.subgroupOf Z)) :
    relativeLeftQuotientMap H Z (z.val * x) q =
      relativeLeftQuotientMap H Z x (rightTranslate (H.subgroupOf Z) z q) := by
  induction q using Quotient.inductionOn with
  | h a =>
    change leftQuotientMap H (a.val * (z.val * x)) = leftQuotientMap H ((a * z).val * x)
    rw [Subgroup.coe_mul, mul_assoc]

/-- The sum over the fiber is unchanged by left multiplication of the representative by an
element of `Z`. -/
theorem tsum_relativeLeftQuotientMap_mul_left [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (φ : LeftQuotient H → E) (z : Z) (x : G) :
    ∑' q, φ (relativeLeftQuotientMap H Z (z.val * x) q) =
      ∑' q, φ (relativeLeftQuotientMap H Z x q) := by
  simp_rw [relativeLeftQuotientMap_mul_left]
  exact (rightTranslate (H.subgroupOf Z) z).toEquiv.tsum_eq
    (fun q => φ (relativeLeftQuotientMap H Z x q))

/-- The sum of a function on `H \ G` over the fiber of `H \ G → Z \ G` above `Z x`, the fiber
being parametrized by `(H ∩ Z) \ Z` through `(H ∩ Z) a ↦ H a x`. -/
def fiberSum [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] (H Z : Subgroup G) (φ : LeftQuotient H → E) : LeftQuotient Z → E :=
  descend Z (fun x => ∑' q, φ (relativeLeftQuotientMap H Z x q))
    (fun z x => tsum_relativeLeftQuotientMap_mul_left φ z x)

@[simp]
theorem fiberSum_mk [TopologicalSpace G] [IsTopologicalGroup G] {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] (φ : LeftQuotient H → E) (x : G) :
    fiberSum H Z φ (leftQuotientMap Z x) = ∑' q, φ (relativeLeftQuotientMap H Z x q) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Each point of the fiber depends measurably on the representative. -/
theorem measurable_comp_relativeLeftQuotientMap {Y : Type*} [MeasurableSpace Y]
    {φ : LeftQuotient H → Y} (hφ : Measurable φ) (q : LeftQuotient (H.subgroupOf Z)) :
    Measurable (fun x => φ (relativeLeftQuotientMap H Z x q)) := by
  induction q using Quotient.inductionOn with
  | h a =>
    change Measurable (fun x => φ (leftQuotientMap H (a.val * x)))
    exact hφ.comp ((leftQuotient_isOpenQuotientMap H).continuous.comp
      (continuous_const.mul continuous_id)).measurable

/-- With finitely many components the fiber sum of a measurable function is measurable. -/
theorem measurable_fiberSum [Finite (LeftQuotient (H.subgroupOf Z))]
    (hZ : IsClosed (Z : Set G)) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {φ : LeftQuotient H → E} (hφ : Measurable φ) :
    Measurable (fiberSum H Z φ) := by
  have := Fintype.ofFinite (LeftQuotient (H.subgroupOf Z))
  apply measurable_descend hZ
  simp_rw [tsum_fintype]
  exact Finset.measurable_sum _ fun q _ => measurable_comp_relativeLeftQuotientMap hφ q

variable (dg : Measure G) [IsFiniteMeasureOnCompacts dg]
  {dh : Measure H} [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
  {dz : Measure Z} [dz.IsHaarMeasure] [dz.IsMulRightInvariant]
  {dhz : Measure (H.subgroupOf Z)} [dhz.IsHaarMeasure] [dhz.IsMulRightInvariant]
  {νH : Measure (LeftQuotient H)} {νZ : Measure (LeftQuotient Z)}

/-- **Integration along the finite fibers**: for compatible quotient measures and counting
measure on the relative quotient, `∫⁻ f dνH = ∫⁻ (∑ over the fiber of f) dνZ`. -/
theorem IsCompatible.lintegral_eq_lintegral_fiberSum (hle : H ≤ Z)
    (hH : IsClosed (H : Set G)) (hZ : IsClosed (Z : Set G))
    (htr : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) dhz dh)
    (hνH : IsCompatible H dg dh νH) (hνZ : IsCompatible Z dg dz νZ)
    (hcount : IsCompatible (H.subgroupOf Z) dz dhz Measure.count)
    (f : LeftQuotient H → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f q ∂νH = ∫⁻ y, fiberSum H Z f y ∂νZ := by
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  have hHZ : IsClosed (H.subgroupOf Z : Set Z) := hH.preimage continuous_subtype_val
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction H hH dh
  let F (g : G) := f (leftQuotientMap H g)
  have hFm : Measurable F := hf.comp (leftQuotient_isOpenQuotientMap H).continuous.measurable
  have hF (l : H) (g : G) : F (l.val * g) = F g := by
    apply congrArg f
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  have hDesc : descend H F hF = f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  have hL : ∫⁻ q, f q ∂νH = ∫⁻ g, F g * (ρ g : ℝ≥0∞) ∂dg := by
    rw [← hνH.lintegral_descend_eq hH hρ F hFm hF, hDesc]
  rw [hL, hνZ.lintegral_eq_lintegral_quotientAverageENNReal hZ (fun g => F g * (ρ g : ℝ≥0∞))
      (hFm.mul hρ.measurable)]
  apply lintegral_congr
  intro q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientAverageENNReal_mk]
    let ρg (z : Z) : ℝ≥0∞ := ρ (z.val * g)
    have hρg : IsNormalizingFunction (H.subgroupOf Z) dhz ρg := by
      refine ⟨hρ.measurable.comp (continuous_subtype_val.mul_const g).measurable,
        fun z => ?_⟩
      have hm : Measurable (fun l : H => (ρ (l.val * (z.val * g)) : ℝ≥0∞)) :=
        hρ.measurable.comp (continuous_subtype_val.mul_const (z.val * g)).measurable
      change (∫⁻ l : H.subgroupOf Z, ρ ((l.val.val * z.val) * g) ∂dhz) = 1
      simp_rw [mul_assoc]
      change (∫⁻ l : H.subgroupOf Z,
        ρ (((Subgroup.subgroupOfEquivOfLe hle l : H) : G) * (z.val * g)) ∂dhz) = 1
      rw [← lintegral_map hm htr.measurable, htr.map_eq, hρ.lintegral_eq_one]
    let Fg (z : Z) := F (z.val * g)
    have hFgm : Measurable Fg := hFm.comp (continuous_subtype_val.mul_const g).measurable
    have hFg (l : H.subgroupOf Z) (z : Z) : Fg (l.val * z) = Fg z := by
      change F ((l.val.val * z.val) * g) = F (z.val * g)
      rw [mul_assoc]
      exact hF ⟨l.val.val, l.property⟩ _
    change (∫⁻ z, Fg z * ρg z ∂dz) = fiberSum H Z f (leftQuotientMap Z g)
    rw [← hcount.lintegral_descend_eq hHZ hρg Fg hFgm hFg]
    have hEq : descend (H.subgroupOf Z) Fg hFg =
        fun q => f (relativeLeftQuotientMap H Z g q) := by
      funext q
      induction q using Quotient.inductionOn with
      | h z => rfl
    have hm : Measurable (fun q => f (relativeLeftQuotientMap H Z g q)) :=
      hf.comp (continuous_relativeLeftQuotientMap H Z g).measurable
    rw [hEq]
    exact lintegral_count' hm

/-- **The quotient measure of the smaller subgroup as a finite sum**: for a normalizing
function `ρ` of `Z`, `νH` is the sum over the relative quotient of the images of `ρ · dg`
under `x ↦ H a x`. -/
theorem IsCompatible.eq_sum_map_relativeLeftQuotientMap (hle : H ≤ Z)
    [Fintype (LeftQuotient (H.subgroupOf Z))]
    (hH : IsClosed (H : Set G)) (hZ : IsClosed (Z : Set G))
    (htr : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) dhz dh)
    (hνH : IsCompatible H dg dh νH) (hνZ : IsCompatible Z dg dz νZ)
    (hcount : IsCompatible (H.subgroupOf Z) dz dhz Measure.count)
    {ρ : G → ℝ≥0∞} (hρ : IsNormalizingFunction Z dz ρ) :
    νH = ∑ q, (dg.withDensity ρ).map (fun x => relativeLeftQuotientMap H Z x q) := by
  have hπ : Measurable (leftQuotientMap Z) := continuous_quotient_mk'.measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hr (q : LeftQuotient (H.subgroupOf Z)) :
      Measurable (fun x => relativeLeftQuotientMap H Z x q) :=
    measurable_comp_relativeLeftQuotientMap measurable_id q
  rw [lintegral_finsetSum_measure,
    hνH.lintegral_eq_lintegral_fiberSum dg hle hH hZ htr hνZ hcount f hf,
    hνZ.eq_map_withDensity hZ hρ, lintegral_map (measurable_fiberSum hZ hf) hπ]
  simp_rw [lintegral_map hf (hr _)]
  have hm : ∀ q ∈ Finset.univ, Measurable (fun x => f (relativeLeftQuotientMap H Z x q)) :=
    fun q _ => hf.comp (hr q)
  rw [← lintegral_finsetSum _ hm]
  refine lintegral_congr fun x => ?_
  rw [fiberSum_mk, tsum_fintype]

/-- **Integration along the finite fibers for integrable functions**: the fiber sum of a
`νH`-integrable function is `νZ`-integrable, with the same integral. -/
theorem IsCompatible.integrable_fiberSum_and_integral_eq (hle : H ≤ Z)
    [Finite (LeftQuotient (H.subgroupOf Z))]
    (hH : IsClosed (H : Set G)) (hZ : IsClosed (Z : Set G))
    (htr : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hle) dhz dh)
    (hνH : IsCompatible H dg dh νH) (hνZ : IsCompatible Z dg dz νZ)
    (hcount : IsCompatible (H.subgroupOf Z) dz dhz Measure.count)
    {φ : LeftQuotient H → ℂ} (hφm : Measurable φ) (hφ : Integrable φ νH) :
    Integrable (fiberSum H Z φ) νZ ∧ ∫ q, φ q ∂νH = ∫ y, fiberSum H Z φ y ∂νZ := by
  have := Fintype.ofFinite (LeftQuotient (H.subgroupOf Z))
  have : LocallyCompactSpace Z := hZ.locallyCompactSpace
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology (Z : Set G)
  have hπ : Measurable (leftQuotientMap Z) := continuous_quotient_mk'.measurable
  obtain ⟨ρ, _, hρ, _⟩ := exists_continuous_isNormalizingFunction Z hZ dz
  set μ := dg.withDensity (fun g => (ρ g : ℝ≥0∞)) with hμ
  have hr (q : LeftQuotient (H.subgroupOf Z)) :
      Measurable (fun x => relativeLeftQuotientMap H Z x q) :=
    measurable_comp_relativeLeftQuotientMap measurable_id q
  have hsum := hνH.eq_sum_map_relativeLeftQuotientMap dg hle hH hZ htr hνZ hcount hρ
  have hνZ' : νZ = μ.map (leftQuotientMap Z) := hνZ.eq_map_withDensity hZ hρ
  have hint (q : LeftQuotient (H.subgroupOf Z)) :
      Integrable φ (μ.map (fun x => relativeLeftQuotientMap H Z x q)) := by
    rw [hsum] at hφ
    exact integrable_finsetSum_measure.mp hφ q (Finset.mem_univ q)
  have hint' (q : LeftQuotient (H.subgroupOf Z)) :
      Integrable (fun x => φ (relativeLeftQuotientMap H Z x q)) μ :=
    (integrable_map_measure hφm.aestronglyMeasurable (hr q).aemeasurable).mp (hint q)
  have hψ : (fiberSum H Z φ) ∘ leftQuotientMap Z =
      fun x => ∑ q, φ (relativeLeftQuotientMap H Z x q) := by
    funext x
    rw [Function.comp_apply, fiberSum_mk, tsum_fintype]
  have hψm := measurable_fiberSum hZ hφm
  refine ⟨?_, ?_⟩
  · rw [hνZ', integrable_map_measure hψm.aestronglyMeasurable hπ.aemeasurable, hψ]
    exact integrable_finsetSum _ fun q _ => hint' q
  · rw [hνZ', integral_map hπ.aemeasurable hψm.aestronglyMeasurable]
    change _ = ∫ x, ((fiberSum H Z φ) ∘ leftQuotientMap Z) x ∂μ
    rw [hψ, integral_finsetSum _ fun q _ => hint' q, hsum,
      integral_finsetSum_measure fun q _ => hint q]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact integral_map (hr q).aemeasurable hφm.aestronglyMeasurable

end Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Local

open MeasureTheory Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped ENNReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- **Integration over the rational components of a twisted centralizer.** -/
theorem componentIntegral : ComponentIntegralStatement.{u, v} := by
  intro G _ _ _ _ _ _ _ _ X _ B hB p H h dg _ m n hc
  dsimp only
  obtain ⟨c⟩ := hc
  have : Finite (LeftQuotient (H.subgroupOf (B.centralizer p))) := c.finite
  -- the finite fiber sum
  have hfib : ∀ φ : LeftQuotient H → ℂ, Measurable φ → Integrable φ m.ν →
      ∃ ψ : LeftQuotient (B.centralizer p) → ℂ, Measurable ψ ∧ Integrable ψ n.ν ∧
        (∀ x : G, ψ (leftQuotientMap (B.centralizer p) x) =
          ∑' q : LeftQuotient (H.subgroupOf (B.centralizer p)),
            φ (relativeLeftQuotientMap H (B.centralizer p) x q)) ∧
        (∫ q, φ q ∂m.ν) = ∫ q, ψ q ∂n.ν := by
    intro φ hφm hφ
    obtain ⟨hi, he⟩ := m.compat.integrable_fiberSum_and_integral_eq dg h m.closed n.closed
      c.transport n.compat c.count hφm hφ
    exact ⟨fiberSum H (B.centralizer p) φ, measurable_fiberSum n.closed hφm, hi,
      fun x => rfl, he⟩
  -- the pushforward
  have hcount : Measure.count (Set.univ : Set (LeftQuotient (H.subgroupOf (B.centralizer p)))) =
      (componentIndex H (B.centralizer p) : ℝ≥0∞) := by
    rw [Measure.count_univ, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
    rfl
  have hmap : m.ν.map (leftQuotientProjection h) =
      (componentIndex H (B.centralizer p) : ℝ≥0∞) • n.ν := by
    rw [← hcount]
    exact IsCompatible.map_leftQuotientProjection h n.closed m.closed c.transport
      n.compat m.compat c.count (by rw [hcount]; exact ENNReal.natCast_ne_top _)
  refine ⟨hfib, hmap, ?_⟩
  -- the character
  intro ω hω f hf
  have hconj : Continuous (fun x => B.conj x p) :=
    hB.continuous_right.comp
      ((hB.continuous_left.comp (continuous_inv.prodMk continuous_const)).prodMk continuous_id)
  by_cases hZ : B.centralizer p ≤ ω.ker
  · refine ⟨fun hn => (hn hZ).elim, ?_⟩
    have hcont : Continuous (weightedOrbit B p le_rfl ω f) := by
      apply (leftQuotient_isOpenQuotientMap (B.centralizer p)).isQuotientMap.continuous_iff.mpr
      rw [weightedOrbit, dite_eq_left hZ]
      exact hω.mul (hf.comp hconj)
    have hpull : weightedOrbit B p h ω f =
        fun q => weightedOrbit B p le_rfl ω f (leftQuotientProjection h q) := by
      rw [weightedOrbit, dite_eq_left (h.trans hZ), weightedOrbit, dite_eq_left hZ]
      funext q
      induction q using Quotient.inductionOn with
      | h x => rfl
    have : Nonempty (LeftQuotient (H.subgroupOf (B.centralizer p))) := ⟨leftQuotientMap _ 1⟩
    have hk : (componentIndex H (B.centralizer p) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    unfold orbital
    rw [hpull, ← integral_map (continuous_leftQuotientProjection h).measurable.aemeasurable
        hcont.aestronglyMeasurable, hmap, integral_smul_measure, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_natCast, inv_mul_cancel_left₀ hk]
  · have hzero : orbital B p h m ω f = 0 := by
      by_cases hH : H ≤ ω.ker
      · have hval : ∀ y : G, weightedOrbit B p h ω f (leftQuotientMap H y) =
            (ω y : ℂ) * f (B.conj y p) := by
          intro y
          rw [weightedOrbit, dite_eq_left hH]
          rfl
        have hcont : Continuous (weightedOrbit B p h ω f) := by
          apply (leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff.mpr
          rw [weightedOrbit, dite_eq_left hH]
          exact hω.mul (hf.comp hconj)
        by_cases hint : Integrable (weightedOrbit B p h ω f) m.ν
        · obtain ⟨ψ, -, -, hψ, he⟩ := hfib _ hcont.measurable hint
          obtain ⟨z₀, hz₀, hz₀ω⟩ := Set.not_subset.mp hZ
          have hω₀ : (ω z₀ : ℂ) ≠ 1 := fun h1 => hz₀ω (Units.val_eq_one.mp h1)
          have hψ0 : ψ = 0 := by
            funext y
            induction y using Quotient.inductionOn with
            | h x =>
              change ψ (leftQuotientMap (B.centralizer p) x) = 0
              rw [hψ]
              -- left multiplication by `z₀` multiplies each term by `ω z₀`
              have hterm : ∀ q : LeftQuotient (H.subgroupOf (B.centralizer p)),
                  weightedOrbit B p h ω f (relativeLeftQuotientMap H (B.centralizer p)
                    ((⟨z₀, hz₀⟩ : B.centralizer p).val * x) q) =
                  (ω z₀ : ℂ) * weightedOrbit B p h ω f
                    (relativeLeftQuotientMap H (B.centralizer p) x q) := by
                intro q
                induction q using Quotient.inductionOn with
                | h a =>
                  change weightedOrbit B p h ω f (leftQuotientMap H (a.val * (z₀ * x))) =
                    (ω z₀ : ℂ) * weightedOrbit B p h ω f (leftQuotientMap H (a.val * x))
                  have ha : B.conj a.val p = p := a.property
                  have hz : B.conj z₀ p = p := hz₀
                  rw [hval, hval]
                  simp only [B.conj_mul, ha, hz, map_mul, Units.val_mul]
                  ring
              have hinv := tsum_relativeLeftQuotientMap_mul_left (weightedOrbit B p h ω f)
                (⟨z₀, hz₀⟩ : B.centralizer p) x
              simp_rw [hterm] at hinv
              rw [tsum_mul_left] at hinv
              have h1 : ((ω z₀ : ℂ) - 1) * ∑' q : LeftQuotient (H.subgroupOf (B.centralizer p)),
                  weightedOrbit B p h ω f (relativeLeftQuotientMap H (B.centralizer p) x q) = 0 := by
                rw [sub_mul, one_mul, hinv, sub_self]
              exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hω₀)
          unfold orbital
          rw [he, hψ0]
          simp
        · unfold orbital
          exact integral_undef hint
      · unfold orbital
        rw [weightedOrbit, dite_eq_right hH]
        simp
    refine ⟨fun _ => hzero, ?_⟩
    rw [hzero, mul_zero, orbital, weightedOrbit, dite_eq_right hZ]
    simp

end Langlands.TraceFormula.Local
