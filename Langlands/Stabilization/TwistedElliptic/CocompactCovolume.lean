import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.ModularCharacterContinuity
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.Global.LeftCosetSemidirectFiniteVolume

/-! # Finite covolume along a closed inclusion with compact quotient -/

noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Langlands.Global.LeftCosetSpace

open QuotientIntegration MeasureTheory.Measure

universe u v

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (j : H →ₜ* G) (hj : IsClosedEmbedding j)
  (Λ : Subgroup H) (hΛ : IsDiscrete (Λ : Set H))
  (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
  (hle : Λ ≤ Γ.comap j.toMonoidHom)

omit [T2Space G] [LocallyCompactSpace G] in
include hj hle in
/-- On each coset, the pullback of the chosen domain meets each `Λ`-orbit
at most once. -/
theorem measure_fundamentalDomain_fiber_le (g : G) :
    (Measure.haar : Measure H) ((fun h => j h * g) ⁻¹' fundamentalDomain Γ hΓ) ≤
      (Measure.haar : Measure H) (fundamentalDomain Λ hΛ) := by
  have : Countable Λ := countable_of_isDiscrete Λ hΛ
  by_contra! h
  obtain ⟨x, hx, y, hy, a, ha, rfl⟩ := (isFundamentalDomain Λ hΛ Measure.haar).exists_ne_one_smul_eq
    ((measurableSet_fundamentalDomain Γ hΓ).preimage
      (j.continuous.mul_const g).measurable).nullMeasurableSet h
  let b : Γ := ⟨j a, hle a.property⟩
  have hb : b = 1 := (fundamentalDomain_unique Γ hΓ (j x * g)).unique (y₁ := b) (y₂ := 1)
    (by
      change j a * (j x * g) ∈ fundamentalDomain Γ hΓ
      rw [← mul_assoc, ← map_mul]
      exact hy)
    (by simpa only [Subgroup.coe_one, one_mul] using (show j x * g ∈ _ from hx))
  apply ha
  apply Subtype.ext
  apply hj.injective
  rw [Subgroup.coe_one, map_one]
  exact congrArg Subtype.val hb

omit [SecondCountableTopology H] in
include hj in
/-- The ambient modular character is trivial when its restriction to a
closed normal cocompact subgroup is trivial. -/
theorem isMulRightInvariant_haar_of_normal_cocompact_embedding
    [CompactSpace (LeftQuotient j.toMonoidHom.range)] [j.toMonoidHom.range.Normal]
    [(Measure.haar : Measure H).IsMulRightInvariant] :
    (Measure.haar : Measure G).IsMulRightInvariant := by
  let L := j.toMonoidHom.range
  have hL : IsClosed (L : Set G) := hj.isClosed_range
  let e : H ≃ₜ* L := {
    toHomeomorph := hj.isEmbedding.toHomeomorph
    map_mul' := fun x y => Subtype.ext (j.map_mul x y) }
  have hmod (a : L) : modularCharacter (a : G) = 1 := by
    obtain ⟨h, rfl⟩ := e.surjective a
    rw [modularCharacter_subgroupEquiv L hL e]
    change modularCharacterFun h = 1
    rw [modularCharacterFun_eq_haarScalarFactor (Measure.haar : Measure H)]
    simp only [map_mul_right_eq_self, haarScalarFactor_self]
  let f : LeftQuotient L → ℝ≥0 := descend L modularCharacter
    (fun h g => by rw [map_mul, hmod, one_mul])
  have hf : Continuous f :=
    (leftQuotient_isOpenQuotientMap L).isQuotientMap.continuous_iff.mpr
      Haar.continuous_modularCharacter_of_locallyCompact
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn
    ⟨leftQuotientMap L 1, mem_univ _⟩ hf.continuousOn
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  have hle' (x : G) : modularCharacter x ≤ 1 := by
    have hm : modularCharacter (g * x) ≤ modularCharacter g :=
      hq (mem_univ (leftQuotientMap L (g * x)))
    rw [map_mul] at hm
    exact le_of_mul_le_mul_left (hm.trans_eq (mul_one _).symm) (modularCharacterFun_pos g)
  refine ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (fun x => ?_) _
  refine le_antisymm (hle' x) ?_
  calc
    1 = modularCharacter x * modularCharacter x⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
    _ ≤ modularCharacter x := mul_le_of_le_one_right (modularCharacterFun_pos x).le (hle' _)

include hj hle in
/-- If `H` embeds as a closed normal cocompact subgroup of `G`,
a discrete subgroup of `G` containing the image of a lattice of `H` has
finite covolume. -/
theorem isFiniteMeasure_haarQuotientMeasure_of_cocompact_embedding
    [CompactSpace (LeftQuotient j.toMonoidHom.range)]
    [j.toMonoidHom.range.Normal]
    [IsFiniteMeasure (haarQuotientMeasure Λ hΛ)] :
    IsFiniteMeasure (haarQuotientMeasure Γ hΓ) := by
  let L := j.toMonoidHom.range
  have hL : IsClosed (L : Set G) := hj.isClosed_range
  have : LocallyCompactSpace L := hL.locallyCompactSpace
  have : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set G)
  let e : H ≃ₜ* L := {
    toHomeomorph := hj.isEmbedding.toHomeomorph
    map_mul' := fun x y => Subtype.ext (j.map_mul x y) }
  have := isMulRightInvariant_haar_of_isFiniteMeasure Λ hΛ
  have := isMulRightInvariant_haar_of_normal_cocompact_embedding j hj
  let μ := (Measure.haar : Measure H).map e
  have : μ.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ e
  have : μ.IsMulRightInvariant := isMulRightInvariant_map e Measure.haar
  let : MeasurableSpace (LeftQuotient L) := borel _
  let : BorelSpace (LeftQuotient L) := ⟨rfl⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists L hL Measure.haar μ
  have : ν.Regular := hν.regular
  let s := fundamentalDomain Γ hΓ
  have hs := measurableSet_fundamentalDomain Γ hΓ
  let c := (Measure.haar : Measure H) (fundamentalDomain Λ hΛ)
  have hb (q : LeftQuotient L) : quotientAverageENNReal L μ (s.indicator 1) q ≤ c := by
    induction q using Quotient.inductionOn with
    | h g =>
      have hm : Measurable fun x : L => s.indicator (1 : G → ℝ≥0∞) (x.val * g) :=
        (measurable_one.indicator hs).comp (continuous_subtype_val.mul_const g).measurable
      have he : Measurable (⇑e) := e.continuous.measurable
      rw [quotientAverageENNReal_mk, show μ = Measure.map e Measure.haar from rfl,
        lintegral_map hm he]
      change (∫⁻ x : H, s.indicator 1 (j x * g) ∂Measure.haar) ≤ c
      have heq : (fun x : H => s.indicator (1 : G → ℝ≥0∞) (j x * g)) =
          ((fun x : H => j x * g) ⁻¹' s).indicator 1 := by
        funext x
        by_cases hx : j x * g ∈ s
        · exact (indicator_of_mem hx _).trans
            (indicator_of_mem (show x ∈ (fun y => j y * g) ⁻¹' s from hx) (1 : H → ℝ≥0∞)).symm
        · exact (indicator_of_notMem hx _).trans
            (indicator_of_notMem (show x ∉ (fun y => j y * g) ⁻¹' s from hx) _).symm
      have ht : MeasurableSet ((fun y => j y * g) ⁻¹' s) :=
        hs.preimage (j.continuous.mul_const g).measurable
      rw [heq, lintegral_indicator_one ht]
      exact measure_fundamentalDomain_fiber_le j hj Λ hΛ Γ hΓ hle g
  constructor
  change quotientMeasure Γ Measure.haar s univ < ∞
  rw [quotientMeasure_univ, ← lintegral_indicator_one hs,
    hν.lintegral_eq_lintegral_quotientAverageENNReal hL _ (measurable_one.indicator hs)]
  apply lt_of_le_of_lt (lintegral_mono hb)
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (haar_fundamentalDomain_ne_top Λ hΛ).lt_top
    isCompact_univ.measure_lt_top

end Langlands.Global.LeftCosetSpace
