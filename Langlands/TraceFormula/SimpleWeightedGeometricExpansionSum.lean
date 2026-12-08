import Langlands.TraceFormula.GeneralLinearInductionTraceComparisonProof
import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum
import Langlands.TraceFormula.WeightedNormOneOrbital

/-!
# A weighted geometric expansion for a finite sum

Choose one rational conjugacy class representative from the families of terms of the
summands. Transport the quotient measures to compare the terms at these representatives.
Triviality of the weight on the rational subgroup makes the transported weighted orbital
integrals equal. The finite sum is then integrated on each retained orbit.
-/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory Langlands.QuotientIntegration
open scoped ENNReal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

local notation "C" => twistedCentralizer (MonoidHom.id G)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem centralizerWeightTrivial_conj (ω : G →* Circle) {δ δ' z : G}
    (hz : z⁻¹ * δ * z = δ') (hωz : ω z = 1)
    (hω : ∀ c ∈ C δ, ω c = 1) : ∀ c ∈ C δ', ω c = 1 := by
  intro c hc
  change c⁻¹ * δ' * c = δ' at hc
  have hc' : z * c * z⁻¹ ∈ C δ := by
    change (z * c * z⁻¹)⁻¹ * δ * (z * c * z⁻¹) = δ
    calc
      _ = z * (c⁻¹ * δ' * c) * z⁻¹ := by rw [← hz]; group
      _ = δ := by rw [hc, ← hz]; group
  simpa [map_mul, hωz] using hω _ hc'

open Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem weightedOrbitalIntegral_eq_of_transport (Γ : Subgroup G) (ω : G →* Circle)
    (hΓ : ∀ z ∈ Γ, ω z = 1) {δ δ' : G}
    (hconj : IsTwistedConjugate Γ (MonoidHom.id G) δ δ')
    [MeasurableSpace (LeftQuotient (C δ))] [MeasurableSpace (LeftQuotient (C δ'))]
    (ν : Measure (LeftQuotient (C δ))) (ν' : Measure (LeftQuotient (C δ')))
    (htransport : ∀ f : G → ℂ, twistedOrbitalIntegral (MonoidHom.id G) δ' ν' f =
      twistedOrbitalIntegral (MonoidHom.id G) δ ν f) (f : G → ℂ) (v v' : ℂ) (hv : v' = v) :
    (if hω' : ∀ c ∈ C δ', ω c = 1 then v' * weightedOrbitalIntegral ω δ' hω' ν' f else 0) =
      (if hω : ∀ c ∈ C δ, ω c = 1 then v * weightedOrbitalIntegral ω δ hω ν f else 0) := by
  classical
  obtain ⟨z, hzΓ, hz⟩ := hconj
  change z⁻¹ * δ * z = δ' at hz
  have hωz := hΓ z hzΓ
  by_cases hω : ∀ c ∈ C δ, ω c = 1
  · have hω' := centralizerWeightTrivial_conj ω hz hωz hω
    rw [dite_eq_left hω, dite_eq_left hω', hv, weightedOrbitalIntegral_eq_twistedOrbitalIntegral,
      weightedOrbitalIntegral_eq_twistedOrbitalIntegral, htransport]
    congr 1
    apply twistedOrbitalIntegral_congr_orbit
    intro x
    have he : x⁻¹ * δ * x = (z⁻¹ * x)⁻¹ * δ' * (z⁻¹ * x) := by rw [← hz]; group
    rw [weightTransfer_conj ω δ hω, he, weightTransfer_conj ω δ' hω']
    simp [map_mul, hωz]
  · have hω' : ¬ ∀ c ∈ C δ', ω c = 1 := by
      intro h
      apply hω
      apply centralizerWeightTrivial_conj ω (z := z⁻¹) _ (by simp [hωz]) h
      rw [← hz]
      group
    rw [dite_eq_right hω, dite_eq_right hω']

omit [MeasurableSpace G] [BorelSpace G] in
private theorem integrable_weightedOrbitFunction (ω : G →* Circle) (hωc : Continuous ω)
    (δ : G) (hω : ∀ c ∈ C δ, ω c = 1)
    [MeasurableSpace (LeftQuotient (C δ))] [BorelSpace (LeftQuotient (C δ))]
    (ν : Measure (LeftQuotient (C δ))) {f : G → ℂ} (hf : Continuous f)
    (hi : Integrable (twistedOrbitFunction (MonoidHom.id G) δ f) ν) :
    Integrable (weightedOrbitFunction ω δ hω f) ν := by
  have hcont : Continuous (weightedOrbitFunction ω δ hω f) := by
    apply continuous_quot_lift
    exact (continuous_subtype_val.comp hωc).mul
      (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  refine hi.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h x =>
    rw [weightedOrbitFunction_mk, twistedOrbitFunction_mk, norm_mul, Circle.norm_coe, one_mul]
    rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem weightedOrbitFunction_finsetSum (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ C δ, ω c = 1) {ι : Type*} (s : Finset ι) (φ : ι → G → ℂ) :
    weightedOrbitFunction ω δ hω (fun x => ∑ k ∈ s, φ k x) =
      fun q => ∑ k ∈ s, weightedOrbitFunction ω δ hω (φ k) q := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => simp only [weightedOrbitFunction_mk, Finset.mul_sum]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem weightedOrbitFunction_eq_zero (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ C δ, ω c = 1) {φ : G → ℂ} (h : ∀ x : G, φ (x⁻¹ * δ * x) = 0) :
    weightedOrbitFunction ω δ hω φ = 0 := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => simp [h x]

/-- A finite sum of continuous tests with weighted expansions has a weighted expansion
whose representatives satisfy the same property. -/
def SimpleWeightedGeometricExpansionSumStatement (Γ : Subgroup G) (ω : G →* Circle)
    (μG : Measure G) (P : G → Prop) : Prop :=
  ∀ [μG.IsMulLeftInvariant], Continuous ω → (∀ z ∈ Γ, ω z = 1) →
  ∀ (N : ℕ) (φ : Fin N → G → ℂ) (t : Fin N → ℂ),
    (∀ k, Continuous (φ k)) →
    (∀ k, ∃ (m : ℕ) (r : Fin m → Γ),
      (∀ j l, IsTwistedConjugate Γ (MonoidHom.id G) (r j : G) (r l : G) → j = l) ∧
      (∀ j, P (r j : G)) ∧
      (∀ q ∈ Γ, (∃ x : G, φ k (x⁻¹ * q * x) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id G) (r j : G) q) ∧
      SimpleWeightedGeometricExpansion Γ ω μG (φ k) (t k) r) →
    ∃ (m : ℕ) (r : Fin m → Γ),
      (∀ j l, IsTwistedConjugate Γ (MonoidHom.id G) (r j : G) (r l : G) → j = l) ∧
      (∀ j, P (r j : G)) ∧
      (∀ q ∈ Γ, (∃ x : G, (∑ k, φ k (x⁻¹ * q * x)) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id G) (r j : G) q) ∧
      SimpleWeightedGeometricExpansion Γ ω μG (fun x => ∑ k, φ k x) (∑ k, t k) r

set_option maxHeartbeats 600000 in
theorem simpleWeightedGeometricExpansionSum (Γ : Subgroup G) (ω : G →* Circle)
    (μG : Measure G) (P : G → Prop) :
    SimpleWeightedGeometricExpansionSumStatement Γ ω μG P := by
  classical
  intro _ hωc hΓ N φ t hφ h
  choose m r hdist hP hcov hexp using h
  let R : (Σ k, Fin (m k)) → Γ := fun i => r i.1 i.2
  let s : Setoid (Σ k, Fin (m k)) :=
    { r := fun i i' => IsTwistedConjugate Γ (MonoidHom.id G) (R i : G) (R i' : G)
      iseqv := ⟨fun i => IsTwistedConjugate.refl Γ _ _, fun h => h.symm,
        fun h h' => h.trans h'⟩ }
  obtain ⟨m', rep, c, hrep, hcrep, hcs⟩ := exists_classRepresentatives s
  obtain ⟨r', hr'⟩ : ∃ r' : Fin m' → Γ, ∀ j, r' j = R (rep j) :=
    ⟨fun j => R (rep j), fun _ => rfl⟩
  have hconj (i : Σ k, Fin (m k)) :
      IsTwistedConjugate Γ (MonoidHom.id G) (r' (c i) : G) (R i : G) := by
    rw [hr']
    exact hrep i
  have hdist' (j l : Fin m')
      (hjl : IsTwistedConjugate Γ (MonoidHom.id G) (r' j : G) (r' l : G)) : j = l := by
    rw [← hcrep j, ← hcrep l]
    rw [hr', hr'] at hjl
    exact hcs _ _ hjl
  have hmiss (k : Fin N) (j' : Fin m') (hk : ∀ j, c ⟨k, j⟩ ≠ j') (x : G) :
      φ k (x⁻¹ * (r' j' : G) * x) = 0 := by
    by_contra hx
    obtain ⟨j, hj⟩ := hcov k _ (r' j').property ⟨x, hx⟩
    apply hk j
    rw [← hcrep j']
    rw [hr'] at hj
    exact hcs _ _ hj
  refine ⟨m', r', hdist', fun j => by rw [hr']; exact hP _ _, ?_, ?_⟩
  · rintro q hq ⟨x, hx⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨j, hj⟩ := hcov k q hq ⟨x, hk⟩
    exact ⟨c ⟨k, j⟩, (hconj ⟨k, j⟩).trans hj⟩
  intro mC hmC mD hmD μC' hR' hF' hP' νC' νD' hc hcD
  let _ : ∀ (k : Fin N) (j : Fin (m k)), MeasurableSpace (LeftQuotient (C (r k j : G))) :=
    fun _ _ => borel _
  have _ : ∀ (k : Fin N) (j : Fin (m k)), BorelSpace (LeftQuotient (C (r k j : G))) :=
    fun _ _ => ⟨rfl⟩
  let _ : ∀ (k : Fin N) (j : Fin (m k)),
      MeasurableSpace (LeftQuotient (Γ.subgroupOf (C (r k j : G)))) := fun _ _ => borel _
  have _ : ∀ (k : Fin N) (j : Fin (m k)),
      BorelSpace (LeftQuotient (Γ.subgroupOf (C (r k j : G)))) := fun _ _ => ⟨rfl⟩
  have htransport (k : Fin N) (j : Fin (m k)) :=
    exists_isCompatible_of_isTwistedConjugate Γ (MonoidHom.id G) (hconj ⟨k, j⟩) μG
      (μC' (c ⟨k, j⟩)) (νC' (c ⟨k, j⟩)) (νD' (c ⟨k, j⟩)) (hc _) (hcD _)
  choose μT hRT hFT hPT νT νΓT hcT hcΓT hvolT hψT using htransport
  have hpiece (k : Fin N) := hexp k (μT k) (νT k) (νΓT k) (hcT k) (hcΓT k)
  have hintk (k : Fin N) (j' : Fin m') :
      Integrable (twistedOrbitFunction (MonoidHom.id G) (r' j' : G) (φ k)) (νC' j') := by
    by_cases hex : ∃ j, c ⟨k, j⟩ = j'
    · obtain ⟨j, rfl⟩ := hex
      exact ((hψT k j (φ k)).1).1 ((hpiece k).2.1 j)
    · push Not at hex
      rw [twistedOrbitFunction_eq_zero (MonoidHom.id G) (r' j' : G) (hmiss k j' hex)]
      exact integrable_zero _ _ _
  let term (j : Fin m') (f : G → ℂ) : ℂ :=
    if hω : ∀ z ∈ C (r' j : G), ω z = 1 then
      ((νD' j Set.univ).toReal : ℂ) * weightedOrbitalIntegral ω (r' j : G) hω (νC' j) f
    else 0
  refine ⟨fun j' => ?_, fun j' => ?_, ?_⟩
  · rcases hi : rep j' with ⟨k, j⟩
    have hcj : c ⟨k, j⟩ = j' := by rw [← hi, hcrep]
    rw [← hcj, ← hvolT k j]
    exact (hpiece k).1 j
  · rw [twistedOrbitFunction_finsetSum]
    exact integrable_finsetSum _ fun k _ => hintk k j'
  · change (∑ k, t k) = ∑ j', term j' (fun x => ∑ k, φ k x)
    have hk (k : Fin N) : t k = ∑ j', term j' (φ k) := by
      rw [(hpiece k).2.2]
      refine Finset.sum_of_injOn (fun j => c ⟨k, j⟩) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro j _ l _ hjl
        have hjl' : IsTwistedConjugate Γ (MonoidHom.id G) (R ⟨k, j⟩ : G) (R ⟨k, l⟩ : G) :=
          (hconj ⟨k, j⟩).symm.trans ((congrArg (fun a => (r' a : G)) hjl ▸ hconj ⟨k, l⟩))
        exact hdist k j l hjl'
      · intro j' _ hj'
        have hex : ∀ j, c ⟨k, j⟩ ≠ j' := fun j hj => hj' ⟨j, Finset.mem_coe.mpr
          (Finset.mem_univ _), hj⟩
        unfold term
        split_ifs with hω
        · rw [weightedOrbitalIntegral,
            weightedOrbitFunction_eq_zero ω (r' j' : G) hω (hmiss k j' hex)]
          simp
        · rfl
      · intro j _
        exact weightedOrbitalIntegral_eq_of_transport Γ ω hΓ (hconj ⟨k, j⟩)
          _ _ (fun f => (hψT k j f).2) (φ k) _ _
          (congrArg (fun x : ℝ≥0∞ => (x.toReal : ℂ)) (hvolT k j))
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hω : ∀ z ∈ C (r' j' : G), ω z = 1
    · simp only [term, dite_eq_left hω, ← Finset.mul_sum]
      unfold weightedOrbitalIntegral
      rw [weightedOrbitFunction_finsetSum, integral_finsetSum _ fun k _ =>
        integrable_weightedOrbitFunction ω hωc _ hω _ (hφ k) (hintk k j')]
    · simp [term, hω]

end Langlands.TraceFormula
