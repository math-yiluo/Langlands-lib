import Langlands.TraceFormula.CompactOpenOrbitalIntegral
import Langlands.Analysis.Local.QuotientMass
import Langlands.BaseChange.RegularTransferMeasures

/-!
# The twisted orbital integral of the unit of a compact open subgroup and the coset condition

For a compact open subgroup `K` of a locally compact group `G` stable under a continuous
endomorphism `θ`, and `δ ∈ K`, the twisted orbital integral of the indicator of `K` at `δ` is
`μ(K) / μ_C(C ∩ K)` exactly when every `x` with `x⁻¹ δ θ(x) ∈ K` lies in `C K`, where
`C = twistedCentralizer θ δ`.  See `UnitTwistedOrbitalCoset.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open Langlands.QuotientIntegration
open scoped ENNReal

universe u

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

namespace Langlands.TraceFormula

/-- The coset condition: every `x` whose twisted conjugate of `δ` lies in `K` is in
`twistedCentralizer θ δ * K`. -/
def IsTwistedCosetCondition {G : Type*} [Group G] (θ : G →* G) (δ : G) (K : Set G) : Prop :=
  ∀ x : G, x⁻¹ * δ * θ x ∈ K → ∃ c ∈ twistedCentralizer θ δ, ∃ k ∈ K, x = c * k

section Unit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (θ : G →* G) (hθc : Continuous θ) (δ : G) (K : OpenSubgroup G)
  (hK : IsCompact (K : Set G)) (hθ : ∀ k ∈ K, θ k ∈ K) (hδ : δ ∈ K)

local notation "C" => twistedCentralizer θ δ

variable [MeasurableSpace (twistedCentralizer θ δ)] [BorelSpace (twistedCentralizer θ δ)]
  [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
  (μG : Measure G) [IsHaarMeasure μG] [μG.Regular]
  (μC : Measure (twistedCentralizer θ δ)) [IsHaarMeasure μC] [μC.Regular]
  [IsMulRightInvariant μC]
  (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))

include hδ in
private theorem twistedConj_one_mem : twistedConj θ (1 : G) δ ∈ K := by
  rw [twistedConj_one]
  exact hδ

/-- The double coset of the identity contributes. -/
def unitTwistedDoubleCoset : compactOpenTwistedDoubleCosets θ δ K :=
  ⟨DoubleCoset.mk C K.toSubgroup 1,
    (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ 1).mpr (twistedConj_one_mem θ δ K hδ)⟩

include hθ hδ in
theorem compactOpenTwistedDoubleCosets_subsingleton_of_coset
    (h : IsTwistedCosetCondition θ δ (K : Set G)) :
    ∀ d : compactOpenTwistedDoubleCosets θ δ K, d = unitTwistedDoubleCoset θ δ K hθ hδ := by
  intro d
  apply Subtype.ext
  have hd := d.property
  obtain ⟨c, hc, k, hk, hx⟩ := h d.val.out hd
  change d.val = DoubleCoset.mk C K.toSubgroup 1
  rw [← DoubleCoset.out_eq' d.val]
  exact DoubleCoset.eq.mpr ⟨c⁻¹, (twistedCentralizer θ δ).inv_mem hc, k⁻¹,
    K.toSubgroup.inv_mem hk, by rw [hx]; group⟩

include hK hθc in
theorem measure_unitTwistedDoubleCoset (hν : IsCompatible C μG μC ν) :
    ν (compactOpenDoubleCoset C K (DoubleCoset.mk C K.toSubgroup 1)) =
      μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G)) := by
  rw [IsCompatible.measure_compactOpenDoubleCoset C μG μC
    (isClosed_twistedCentralizer θ hθc δ) K hK ν hν 1]
  congr 2
  ext h
  simp

include hK hθc in
theorem unitMass_pos_lt_top :
    0 < μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G)) ∧
      μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G)) < ⊤ := by
  have hCcl : IsClosed (C : Set G) := isClosed_twistedCentralizer θ hθc δ
  have hGK : 0 < μG (K : Set G) := K.isOpen.measure_pos μG ⟨1, K.one_mem⟩
  have hGK' : μG (K : Set G) < ⊤ := hK.measure_lt_top
  have hopen : IsOpen (Subtype.val ⁻¹' (K : Set G) : Set C) :=
    K.isOpen.preimage continuous_subtype_val
  have hcpt : IsCompact (Subtype.val ⁻¹' (K : Set G) : Set C) :=
    hCcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hCK : 0 < μC (Subtype.val ⁻¹' (K : Set G)) :=
    hopen.measure_pos μC ⟨1, K.one_mem⟩
  have hCK' : μC (Subtype.val ⁻¹' (K : Set G)) < ⊤ := hcpt.measure_lt_top
  exact ⟨ENNReal.div_pos hGK.ne' hCK'.ne, ENNReal.div_lt_top hGK'.ne hCK.ne'⟩

include hK hθc hθ hδ in
/-- Under the coset condition, the twisted orbital integral of the indicator of `K` is
`μ_G(K) / μ_C(C ∩ K)`. -/
theorem twistedOrbitalIntegral_unit_of_coset [SeparableSpace G] (hν : IsCompatible C μG μC ν)
    (h : IsTwistedCosetCondition θ δ (K : Set G)) :
    twistedOrbitalIntegral θ δ ν ((K : Set G).indicator fun _ => (1 : ℂ)) =
      (((μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G))).toReal : ℝ) : ℂ) := by
  rw [twistedOrbitalIntegral_compactOpen θ δ K hθ ν]
  have hsub := compactOpenTwistedDoubleCosets_subsingleton_of_coset θ δ K hθ hδ h
  rw [tsum_eq_single (unitTwistedDoubleCoset θ δ K hθ hδ) (fun d hd => (hd (hsub d)).elim)]
  change ((ν (compactOpenDoubleCoset C K (DoubleCoset.mk C K.toSubgroup 1))).toReal : ℂ) = _
  rw [measure_unitTwistedDoubleCoset θ hθc δ K hK μG μC ν hν]

include hK hθc hθ hδ in
/-- Conversely, if the twisted orbital integral of the indicator of `K` equals
`μ_G(K) / μ_C(C ∩ K)`, the coset condition holds. -/
theorem coset_of_twistedOrbitalIntegral_unit [SeparableSpace G] (hν : IsCompatible C μG μC ν)
    (h : twistedOrbitalIntegral θ δ ν ((K : Set G).indicator fun _ => (1 : ℂ)) =
      (((μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G))).toReal : ℝ) : ℂ)) :
    IsTwistedCosetCondition θ δ (K : Set G) := by
  classical
  let A := compactOpenTwistedDoubleCosets θ δ K
  let m : A → ℝ≥0∞ := fun d => ν (compactOpenDoubleCoset C K d.val)
  let u : A := unitTwistedDoubleCoset θ δ K hθ hδ
  have hmu : m u = μG (K : Set G) / μC (Subtype.val ⁻¹' (K : Set G)) :=
    measure_unitTwistedDoubleCoset θ hθc δ K hK μG μC ν hν
  obtain ⟨hpos, hfin⟩ := unitMass_pos_lt_top θ hθc δ K hK μG μC
  rw [twistedOrbitalIntegral_compactOpen θ δ K hθ ν] at h
  have hreal : (∑' d : A, m d).toReal = (m u).toReal := by
    rw [hmu]
    exact_mod_cast h
  have hsum_ne : (∑' d : A, m d) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top, hmu] at hreal
    exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne hreal
  have hsum : (∑' d : A, m d) = m u :=
    (ENNReal.toReal_eq_toReal_iff' hsum_ne (hmu ▸ hfin.ne)).mp hreal
  have hopen : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  intro x hx
  let d : A := ⟨DoubleCoset.mk C K.toSubgroup x,
    (compactOpenTwistedDoubleCosets_mk_iff θ δ K hθ x).mpr hx⟩
  by_cases hdu : d = u
  · have hmk : DoubleCoset.mk C K.toSubgroup x = DoubleCoset.mk C K.toSubgroup 1 :=
      congrArg Subtype.val hdu
    obtain ⟨c, hc, k, hk, hck⟩ := DoubleCoset.eq.mp hmk
    refine ⟨c⁻¹, (twistedCentralizer θ δ).inv_mem hc, k⁻¹, K.toSubgroup.inv_mem hk, ?_⟩
    calc x = c⁻¹ * (c * x * k) * k⁻¹ := by group
      _ = c⁻¹ * k⁻¹ := by rw [← hck]; group
  · exfalso
    have hdpos : 0 < m d := by
      apply (isOpen_compactOpenDoubleCoset C K d.val).measure_pos ν
      exact ⟨leftQuotientMap C x, (leftQuotientMap_mem_compactOpenDoubleCoset C K x _).mpr rfl⟩
    have hle : m u + m d ≤ ∑' d : A, m d := by
      have := ENNReal.sum_le_tsum (f := m) ({u, d} : Finset A)
      rwa [Finset.sum_pair (Ne.symm hdu)] at this
    rw [hsum] at hle
    have hfin' : m u ≠ ⊤ := hmu ▸ hfin.ne
    have : m d ≤ 0 := by
      have h2 : m u + m d ≤ m u + 0 := by rwa [add_zero]
      exact (ENNReal.add_le_add_iff_left hfin').mp h2
    exact (lt_of_lt_of_le hdpos this).false

end Unit

end Langlands.TraceFormula
