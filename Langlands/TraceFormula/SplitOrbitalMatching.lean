import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureExistence

/-!
# Matching of twisted orbital integrals through finite product decompositions

Two groups `X ≃ (Π i, H i) × J` and `X' ≃ (Π i, H' i) × J'`, decomposed compatibly with
twists, carry the product measures `P` and `P'` of local measures and of tail measures.  If the
local twisted orbital integrals of `f i` at `δ_i` and of `f' i` at `γ_i` agree for one pair of
centralizer measures `(mC i, mC' i)`, the tails satisfy the coset condition for compact open
subgroups `U`, `U'` of equal tail measure, and the centralizer measures `M`, `M'` of `δ`, `γ` are
related on one box by `M(box) = s M'(box')`, then for all quotient measures `ν`, `ν'` compatible
with `(κ P, M)` and `(κ' P', M')` the orbital integrals of the product functions satisfy
`s κ' · TO(F) = κ · TO(F')`.  The module also shows that a right-invariant finite product of
measures has right-invariant factors.  See `SplitOrbitalMatching.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe v

namespace Langlands.TraceFormula

attribute [local instance high] leftQuotientBorel
attribute [local instance] leftQuotientBorelSpace subgroupBorelSpace' subgroupSecondCountable'

/-- A Haar measure on a locally compact second countable group is regular. -/
theorem regular_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] : μ.Regular := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  exact Measure.regular_of_isMulLeftInvariant hK ⟨1, mem_interior_iff_mem_nhds.mpr hK1⟩
    hK.measure_lt_top.ne

section RightInvariantFactors

variable {A B : Type*} [Group A] [Group B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableMul A] [MeasurableMul B]

/-- If a product measure is right invariant and the second factor gives some measurable set
positive finite measure, the first factor is right invariant. -/
theorem isMulRightInvariant_fst_of_prod (μ : Measure A) (ν : Measure B) [SigmaFinite μ]
    [SigmaFinite ν] [IsMulRightInvariant (μ.prod ν)] (t : Set B) (ht : MeasurableSet t)
    (ht0 : ν t ≠ 0) (httop : ν t ≠ ∞) : IsMulRightInvariant μ := by
  refine ⟨fun g => ?_⟩
  ext s hs
  have h := map_mul_right_eq_self (μ.prod ν) ((g, 1) : A × B)
  have hmeas : Measurable (fun p : A × B => p * (g, 1)) :=
    ((measurable_mul_const g).comp measurable_fst).prodMk
      ((measurable_mul_const (1 : B)).comp measurable_snd)
  have hpre : (fun p : A × B => p * (g, 1)) ⁻¹' (s ×ˢ t) = ((fun a => a * g) ⁻¹' s) ×ˢ t := by
    ext p
    simp
  have h2 := congrArg (fun ρ : Measure (A × B) => ρ (s ×ˢ t)) h
  rw [Measure.map_apply hmeas (hs.prod ht), hpre, Measure.prod_prod, Measure.prod_prod] at h2
  rw [Measure.map_apply (measurable_mul_const g) hs]
  exact (ENNReal.mul_left_inj ht0 httop).mp h2

/-- If a product measure is right invariant and the first factor gives some measurable set
positive finite measure, the second factor is right invariant. -/
theorem isMulRightInvariant_snd_of_prod (μ : Measure A) (ν : Measure B) [SigmaFinite μ]
    [SigmaFinite ν] [IsMulRightInvariant (μ.prod ν)] (t : Set A) (ht : MeasurableSet t)
    (ht0 : μ t ≠ 0) (httop : μ t ≠ ∞) : IsMulRightInvariant ν := by
  refine ⟨fun g => ?_⟩
  ext s hs
  have h := map_mul_right_eq_self (μ.prod ν) ((1, g) : A × B)
  have hmeas : Measurable (fun p : A × B => p * (1, g)) :=
    ((measurable_mul_const (1 : A)).comp measurable_fst).prodMk
      ((measurable_mul_const g).comp measurable_snd)
  have hpre : (fun p : A × B => p * (1, g)) ⁻¹' (t ×ˢ s) = t ×ˢ ((fun a => a * g) ⁻¹' s) := by
    ext p
    simp
  have h2 := congrArg (fun ρ : Measure (A × B) => ρ (t ×ˢ s)) h
  rw [Measure.map_apply hmeas (ht.prod hs), hpre, Measure.prod_prod, Measure.prod_prod] at h2
  rw [Measure.map_apply (measurable_mul_const g) hs]
  exact (ENNReal.mul_right_inj ht0 httop).mp h2

/-- If a finite product measure is right invariant and every factor gives some measurable set
positive finite measure, every factor is right invariant. -/
theorem isMulRightInvariant_of_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul (G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [IsMulRightInvariant (Measure.pi μ)]
    (t : ∀ i, Set (G i)) (ht : ∀ i, MeasurableSet (t i)) (ht0 : ∀ i, μ i (t i) ≠ 0)
    (httop : ∀ i, μ i (t i) ≠ ∞) (k : ι) : IsMulRightInvariant (μ k) := by
  refine ⟨fun g => ?_⟩
  ext s hs
  have h := map_mul_right_eq_self (Measure.pi μ) (Pi.mulSingle k g)
  have hmeas : Measurable (fun p : ∀ i, G i => p * Pi.mulSingle k g) := measurable_mul_const _
  let C : ∀ i, Set (G i) := Function.update t k s
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    by_cases hi : i = k
    · subst hi; simp [C, hs]
    · simp [C, hi, ht i]
  let C' : ∀ i, Set (G i) := Function.update t k ((fun a => a * g) ⁻¹' s)
  have hpre : (fun p : ∀ i, G i => p * Pi.mulSingle k g) ⁻¹' Set.pi Set.univ C =
      Set.pi Set.univ C' := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Pi.mul_apply, C, C']
    refine forall_congr' fun i => ?_
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  have h2 := congrArg (fun ρ : Measure (∀ i, G i) => ρ (Set.pi Set.univ C)) h
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hC), hpre, Measure.pi_pi, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun i => μ i (C i)) (Finset.mem_univ k)] at h2
  have hrest : ∏ i ∈ Finset.univ.erase k, μ i (C' i) = ∏ i ∈ Finset.univ.erase k, μ i (C i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp [C, C', hik]
  rw [hrest] at h2
  have hne0 : ∏ i ∈ Finset.univ.erase k, μ i (C i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simpa [C, hik] using ht0 i
  have hnetop : ∏ i ∈ Finset.univ.erase k, μ i (C i) ≠ ∞ := by
    apply ENNReal.prod_ne_top
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simpa [C, hik] using httop i
  have h3 := (ENNReal.mul_left_inj hne0 hnetop).mp h2
  simp only [C, C', Function.update_self] at h3
  rw [Measure.map_apply (measurable_mul_const g) hs]
  exact h3

end RightInvariantFactors

section Matching

variable {m : ℕ}
  {H : Fin m → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {J X : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (D : (∀ i, H i) × J ≃ₜ* X) (θ : ∀ i, H i →* H i) (hθc : ∀ i, Continuous (θ i))
  (θJ : J →* J) (hθJc : Continuous θJ) (Θ : X →* X)
  (hΘ : ∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2)) (δ : X)
  {H' : Fin m → Type v} [∀ i, Group (H' i)] [∀ i, TopologicalSpace (H' i)]
  [∀ i, IsTopologicalGroup (H' i)] [∀ i, T2Space (H' i)] [∀ i, LocallyCompactSpace (H' i)]
  [∀ i, SecondCountableTopology (H' i)] [∀ i, MeasurableSpace (H' i)] [∀ i, BorelSpace (H' i)]
  {J' X' : Type v} [Group J'] [TopologicalSpace J'] [IsTopologicalGroup J'] [T2Space J']
  [LocallyCompactSpace J'] [SecondCountableTopology J'] [MeasurableSpace J'] [BorelSpace J']
  [Group X'] [TopologicalSpace X'] [IsTopologicalGroup X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  (D' : (∀ i, H' i) × J' ≃ₜ* X') (θ' : ∀ i, H' i →* H' i) (hθc' : ∀ i, Continuous (θ' i))
  (θJ' : J' →* J') (hθJc' : Continuous θJ') (Θ' : X' →* X')
  (hΘ' : ∀ p, Θ' (D' p) = D' (piTwist θ' p.1, θJ' p.2)) (γ : X')

/-- The box of elements of the twisted centralizer of `δ` whose components lie in given sets. -/
def splitCentralizerBox (B : ∀ i, Set (twistedCentralizer (θ i) ((D.symm δ).1 i)))
    (BJ : Set (twistedCentralizer θJ (D.symm δ).2)) : Set (twistedCentralizer Θ δ) :=
  {c | (∀ i, splitCentralizerEval D θ θJ Θ hΘ δ c i ∈ B i) ∧
    splitCentralizerTail D θ θJ Θ hΘ δ c ∈ BJ}

/-- The product function on `X` attached to factor functions and a tail subgroup. -/
def splitProductFunction (f : ∀ i, H i → ℂ) (U : Set J) (x : X) : ℂ :=
  (∏ i, f i ((D.symm x).1 i)) * U.indicator (fun _ => (1 : ℂ)) (D.symm x).2

include hθc hθJc hθc' hθJc' in
/-- **Matching through finite product decompositions.** -/
theorem splitOrbital_matching
    (μ : ∀ i, Measure (H i)) [hμ : ∀ i, IsHaarMeasure (μ i)]
    [hrμ : ∀ i, IsMulRightInvariant (μ i)]
    (μ' : ∀ i, Measure (H' i)) [hμ' : ∀ i, IsHaarMeasure (μ' i)]
    [hrμ' : ∀ i, IsMulRightInvariant (μ' i)]
    (mC : ∀ i, Measure (twistedCentralizer (θ i) ((D.symm δ).1 i)))
    [hmC : ∀ i, IsHaarMeasure (mC i)] [hrmC : ∀ i, IsMulRightInvariant (mC i)]
    (mC' : ∀ i, Measure (twistedCentralizer (θ' i) ((D'.symm γ).1 i)))
    [hmC' : ∀ i, IsHaarMeasure (mC' i)] [hrmC' : ∀ i, IsMulRightInvariant (mC' i)]
    (f : ∀ i, H i → ℂ) (f' : ∀ i, H' i → ℂ)
    (hloc : ∀ i (ν₁ : Measure (LeftQuotient (twistedCentralizer (θ i) ((D.symm δ).1 i))))
      (ν₂ : Measure (LeftQuotient (twistedCentralizer (θ' i) ((D'.symm γ).1 i)))),
      IsCompatible _ (μ i) (mC i) ν₁ → IsCompatible _ (μ' i) (mC' i) ν₂ →
      twistedOrbitalIntegral (θ i) ((D.symm δ).1 i) ν₁ (f i) =
        twistedOrbitalIntegral (θ' i) ((D'.symm γ).1 i) ν₂ (f' i))
    (B : ∀ i, Set (twistedCentralizer (θ i) ((D.symm δ).1 i))) (hB : ∀ i, MeasurableSet (B i))
    (B' : ∀ i, Set (twistedCentralizer (θ' i) ((D'.symm γ).1 i)))
    (hB' : ∀ i, MeasurableSet (B' i)) (hBB' : ∀ i, mC i (B i) = mC' i (B' i))
    (hB0 : ∀ i, mC i (B i) ≠ 0) (hBtop : ∀ i, mC i (B i) ≠ ∞)
    (μJ : Measure J) [IsHaarMeasure μJ] [IsMulRightInvariant μJ] (U : OpenSubgroup J)
    (hU : IsCompact (U : Set J)) (hθU : ∀ k ∈ U, θJ k ∈ U) (hδU : (D.symm δ).2 ∈ U)
    (mJ : Measure (twistedCentralizer θJ (D.symm δ).2)) [IsHaarMeasure mJ]
    [IsMulRightInvariant mJ]
    (hcoset : IsTwistedCosetCondition θJ (D.symm δ).2 (U : Set J))
    (μJ' : Measure J') [IsHaarMeasure μJ'] [IsMulRightInvariant μJ'] (U' : OpenSubgroup J')
    (hU' : IsCompact (U' : Set J')) (hθU' : ∀ k ∈ U', θJ' k ∈ U') (hγU' : (D'.symm γ).2 ∈ U')
    (mJ' : Measure (twistedCentralizer θJ' (D'.symm γ).2)) [IsHaarMeasure mJ']
    [IsMulRightInvariant mJ']
    (hcoset' : IsTwistedCosetCondition θJ' (D'.symm γ).2 (U' : Set J'))
    (hμJ : μJ (U : Set J) = μJ' (U' : Set J'))
    (κ κ' s : ℝ≥0)
    (μX : Measure X) (hμX : μX = κ • Measure.map D ((Measure.pi μ).prod μJ))
    (μX' : Measure X') (hμX' : μX' = κ' • Measure.map D' ((Measure.pi μ').prod μJ'))
    (M : Measure (twistedCentralizer Θ δ)) [IsMulRightInvariant M] [IsFiniteMeasureOnCompacts M]
    [M.IsOpenPosMeasure]
    (M' : Measure (twistedCentralizer Θ' γ)) [IsMulRightInvariant M']
    [IsFiniteMeasureOnCompacts M'] [M'.IsOpenPosMeasure]
    (hbox : M (splitCentralizerBox D θ θJ Θ hΘ δ B (Subtype.val ⁻¹' (U : Set J))) =
      s * M' (splitCentralizerBox D' θ' θJ' Θ' hΘ' γ B' (Subtype.val ⁻¹' (U' : Set J'))))
    (ν : Measure (LeftQuotient (twistedCentralizer Θ δ)))
    (hν : IsCompatible (twistedCentralizer Θ δ) μX M ν)
    (ν' : Measure (LeftQuotient (twistedCentralizer Θ' γ)))
    (hν' : IsCompatible (twistedCentralizer Θ' γ) μX' M' ν') :
    ((s * κ' : ℝ≥0) : ℂ) * twistedOrbitalIntegral Θ δ ν (splitProductFunction D f (U : Set J)) =
      (κ : ℂ) * twistedOrbitalIntegral Θ' γ ν' (splitProductFunction D' f' (U' : Set J')) := by
  -- closedness of the centralizers
  have hCi : ∀ i, IsClosed (twistedCentralizer (θ i) ((D.symm δ).1 i) : Set (H i)) :=
    fun i => isClosed_twistedCentralizer (θ i) (hθc i) _
  have hCi' : ∀ i, IsClosed (twistedCentralizer (θ' i) ((D'.symm γ).1 i) : Set (H' i)) :=
    fun i => isClosed_twistedCentralizer (θ' i) (hθc' i) _
  have hCJ : IsClosed (twistedCentralizer θJ (D.symm δ).2 : Set J) :=
    isClosed_twistedCentralizer θJ hθJc _
  have hCJ' : IsClosed (twistedCentralizer θJ' (D'.symm γ).2 : Set J') :=
    isClosed_twistedCentralizer θJ' hθJc' _
  have hΘc : Continuous Θ := by
    have : (Θ : X → X) = D ∘ (fun p => (piTwist θ p.1, θJ p.2)) ∘ D.symm := by
      funext x
      have := hΘ (D.symm x)
      simp only [ContinuousMulEquiv.apply_symm_apply] at this
      exact this
    rw [this]
    exact D.continuous.comp ((((continuous_piTwist θ hθc).comp continuous_fst).prodMk
      (hθJc.comp continuous_snd)).comp D.symm.continuous)
  have hΘc' : Continuous Θ' := by
    have : (Θ' : X' → X') = D' ∘ (fun p => (piTwist θ' p.1, θJ' p.2)) ∘ D'.symm := by
      funext x
      have := hΘ' (D'.symm x)
      simp only [ContinuousMulEquiv.apply_symm_apply] at this
      exact this
    rw [this]
    exact D'.continuous.comp ((((continuous_piTwist θ' hθc').comp continuous_fst).prodMk
      (hθJc'.comp continuous_snd)).comp D'.symm.continuous)
  have hC : IsClosed (twistedCentralizer Θ δ : Set X) := isClosed_twistedCentralizer Θ hΘc δ
  have hC' : IsClosed (twistedCentralizer Θ' γ : Set X') := isClosed_twistedCentralizer Θ' hΘc' γ
  have := fun i => (hCi i).locallyCompactSpace
  have := fun i => (hCi' i).locallyCompactSpace
  have := hCJ.locallyCompactSpace
  have := hCJ'.locallyCompactSpace
  have := hC.locallyCompactSpace
  have := hC'.locallyCompactSpace
  have : ∀ i, (μ i).Regular := fun i => regular_of_isHaarMeasure (μ i)
  have : ∀ i, (μ' i).Regular := fun i => regular_of_isHaarMeasure (μ' i)
  have : ∀ i, (mC i).Regular := fun i => regular_of_isHaarMeasure (mC i)
  have : ∀ i, (mC' i).Regular := fun i => regular_of_isHaarMeasure (mC' i)
  have : μJ.Regular := regular_of_isHaarMeasure μJ
  have : μJ'.Regular := regular_of_isHaarMeasure μJ'
  have : mJ.Regular := regular_of_isHaarMeasure mJ
  have : mJ'.Regular := regular_of_isHaarMeasure mJ'
  -- local compatible quotient measures
  have hex : ∀ i, ∃ ν₁ : Measure (LeftQuotient (twistedCentralizer (θ i) ((D.symm δ).1 i))),
      IsCompatible _ (μ i) (mC i) ν₁ := fun i =>
    compatibleMeasureExists (twistedCentralizer (θ i) ((D.symm δ).1 i)) (hCi i) (μ i) (mC i)
  have hex' : ∀ i, ∃ ν₂ : Measure (LeftQuotient (twistedCentralizer (θ' i) ((D'.symm γ).1 i))),
      IsCompatible _ (μ' i) (mC' i) ν₂ := fun i =>
    compatibleMeasureExists (twistedCentralizer (θ' i) ((D'.symm γ).1 i)) (hCi' i) (μ' i)
      (mC' i)
  choose νl hνl using hex
  choose νl' hνl' using hex'
  obtain ⟨νJ, hνJ⟩ :=
    compatibleMeasureExists (twistedCentralizer θJ (D.symm δ).2) hCJ μJ mJ
  obtain ⟨νJ', hνJ'⟩ :=
    compatibleMeasureExists (twistedCentralizer θJ' (D'.symm γ).2) hCJ' μJ' mJ'
  -- the product formulas
  obtain ⟨M₀, ν₀, hM₀f, hM₀o, hR₀, hc₀, hTO₀, hbox₀⟩ :=
    splitTwistedOrbital_product D θ hθc θJ hθJc Θ hΘ δ μ mC νl hνl μJ U hU hθU hδU mJ νJ hνJ
      hcoset
  obtain ⟨M₀', ν₀', hM₀f', hM₀o', hR₀', hc₀', hTO₀', hbox₀'⟩ :=
    splitTwistedOrbital_product D' θ' hθc' θJ' hθJc' Θ' hΘ' γ μ' mC' νl' hνl' μJ' U' hU' hθU'
      hγU' mJ' νJ' hνJ' hcoset'
  have := hM₀f
  have := hM₀o
  have := hR₀
  have := hM₀f'
  have := hM₀o'
  have := hR₀'
  -- the given centralizer measures are multiples of the product ones
  obtain ⟨d, hd0, hMd⟩ := exists_eq_smul_of_isMulRightInvariant M₀ M
  obtain ⟨d', hd0', hMd'⟩ := exists_eq_smul_of_isMulRightInvariant M₀' M'
  -- the compatible measures are multiples of the product ones
  have hsc : d • ν = κ • ν₀ :=
    IsCompatible.smul_eq_smul hC hc₀ hν hμX hMd
  have hsc' : d' • ν' = κ' • ν₀' :=
    IsCompatible.smul_eq_smul hC' hc₀' hν' hμX' hMd'
  have hTOd : (d : ℂ) * twistedOrbitalIntegral Θ δ ν (splitProductFunction D f (U : Set J)) =
      (κ : ℂ) * twistedOrbitalIntegral Θ δ ν₀ (splitProductFunction D f (U : Set J)) := by
    have h := congrArg (fun ρ => ∫ q, twistedOrbitFunction Θ δ
      (splitProductFunction D f (U : Set J)) q ∂ρ) hsc
    simp only [integral_smul_nnreal_measure] at h
    simpa only [twistedOrbitalIntegral, NNReal.smul_def, Complex.real_smul] using h
  have hTOd' : (d' : ℂ) * twistedOrbitalIntegral Θ' γ ν'
        (splitProductFunction D' f' (U' : Set J')) =
      (κ' : ℂ) * twistedOrbitalIntegral Θ' γ ν₀' (splitProductFunction D' f' (U' : Set J')) := by
    have h := congrArg (fun ρ => ∫ q, twistedOrbitFunction Θ' γ
      (splitProductFunction D' f' (U' : Set J')) q ∂ρ) hsc'
    simp only [integral_smul_nnreal_measure] at h
    simpa only [twistedOrbitalIntegral, NNReal.smul_def, Complex.real_smul] using h
  -- the products of the local factors agree
  have hprod : (∏ i, twistedOrbitalIntegral (θ i) ((D.symm δ).1 i) (νl i) (f i)) =
      ∏ i, twistedOrbitalIntegral (θ' i) ((D'.symm γ).1 i) (νl' i) (f' i) :=
    Finset.prod_congr rfl fun i _ => hloc i (νl i) (νl' i) (hνl i) (hνl' i)
  -- tail masses
  set a := mJ (Subtype.val ⁻¹' (U : Set J)) with ha_def
  set a' := mJ' (Subtype.val ⁻¹' (U' : Set J')) with ha'_def
  set u := μJ (U : Set J) with hu_def
  obtain ⟨hpos, hfin⟩ := unitMass_pos_lt_top θJ hθJc (D.symm δ).2 U hU μJ mJ
  obtain ⟨hpos', hfin'⟩ := unitMass_pos_lt_top θJ' hθJc' (D'.symm γ).2 U' hU' μJ' mJ'
  have hopen : IsOpen (Subtype.val ⁻¹' (U : Set J) : Set (twistedCentralizer θJ (D.symm δ).2)) :=
    U.isOpen.preimage continuous_subtype_val
  have hcpt : IsCompact (Subtype.val ⁻¹' (U : Set J) :
      Set (twistedCentralizer θJ (D.symm δ).2)) :=
    hCJ.isClosedEmbedding_subtypeVal.isCompact_preimage hU
  have hopen' : IsOpen (Subtype.val ⁻¹' (U' : Set J') :
      Set (twistedCentralizer θJ' (D'.symm γ).2)) :=
    U'.isOpen.preimage continuous_subtype_val
  have hcpt' : IsCompact (Subtype.val ⁻¹' (U' : Set J') :
      Set (twistedCentralizer θJ' (D'.symm γ).2)) :=
    hCJ'.isClosedEmbedding_subtypeVal.isCompact_preimage hU'
  have ha0 : a ≠ 0 := (hopen.measure_pos mJ ⟨1, U.one_mem⟩).ne'
  have hatop : a ≠ ∞ := hcpt.measure_lt_top.ne
  have ha0' : a' ≠ 0 := (hopen'.measure_pos mJ' ⟨1, U'.one_mem⟩).ne'
  have hatop' : a' ≠ ∞ := hcpt'.measure_lt_top.ne
  have hu0 : u ≠ 0 := (U.isOpen.measure_pos μJ ⟨1, U.one_mem⟩).ne'
  have hutop : u ≠ ∞ := hU.measure_lt_top.ne
  -- the box relation determines the ratio of the scalars
  have hmeasU : MeasurableSet (Subtype.val ⁻¹' (U : Set J) :
      Set (twistedCentralizer θJ (D.symm δ).2)) := hopen.measurableSet
  have hmeasU' : MeasurableSet (Subtype.val ⁻¹' (U' : Set J') :
      Set (twistedCentralizer θJ' (D'.symm γ).2)) := hopen'.measurableSet
  have hb₁ := hbox₀ B hB _ hmeasU
  have hb₂ := hbox₀' B' hB' _ hmeasU'
  have hPB : (∏ i, mC i (B i)) = ∏ i, mC' i (B' i) := Finset.prod_congr rfl fun i _ => hBB' i
  set P := ∏ i, mC i (B i) with hP_def
  have hP0 : P ≠ 0 := by
    rw [hP_def, Finset.prod_ne_zero_iff]
    exact fun i _ => hB0 i
  have hPtop : P ≠ ∞ := ENNReal.prod_ne_top fun i _ => hBtop i
  have hboxM : M (splitCentralizerBox D θ θJ Θ hΘ δ B (Subtype.val ⁻¹' (U : Set J))) =
      d * (P * a) := by
    rw [hMd, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact congrArg _ hb₁
  have hboxM' : M' (splitCentralizerBox D' θ' θJ' Θ' hΘ' γ B' (Subtype.val ⁻¹' (U' : Set J'))) =
      d' * (P * a') := by
    rw [hMd', Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hPB]
    exact congrArg _ hb₂
  rw [hboxM, hboxM'] at hbox
  have hkey : (d : ℝ) * a.toReal = s * d' * a'.toReal := by
    have h := congrArg ENNReal.toReal hbox
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    have hPr : P.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hP0, hPtop⟩
    have : (d : ℝ) * a.toReal * P.toReal = s * d' * a'.toReal * P.toReal := by
      linarith [h]
    exact mul_right_cancel₀ hPr this
  -- assemble
  have hTO₁ := hTO₀ f
  have hTO₂ := hTO₀' f'
  change twistedOrbitalIntegral Θ δ ν₀ (splitProductFunction D f (U : Set J)) = _ at hTO₁
  change twistedOrbitalIntegral Θ' γ ν₀' (splitProductFunction D' f' (U' : Set J')) = _ at hTO₂
  rw [hTO₁] at hTOd
  rw [hTO₂, ← hprod, ← hμJ] at hTOd'
  rw [ENNReal.toReal_div] at hTOd hTOd'
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hd' : (d' : ℂ) ≠ 0 := by exact_mod_cast hd0'
  have har : (a.toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_ne_zero.mpr ⟨ha0, hatop⟩)
  have har' : (a'.toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_ne_zero.mpr ⟨ha0', hatop'⟩)
  have hkeyC : (d : ℂ) * (a.toReal : ℂ) = (s : ℂ) * d' * (a'.toReal : ℂ) := by
    exact_mod_cast hkey
  set T := twistedOrbitalIntegral Θ δ ν (splitProductFunction D f (U : Set J))
  set T' := twistedOrbitalIntegral Θ' γ ν' (splitProductFunction D' f' (U' : Set J'))
  set P₀ := ∏ i, twistedOrbitalIntegral (θ i) ((D.symm δ).1 i) (νl i) (f i)
  have e1 : T = (κ : ℂ) * (P₀ * ((u.toReal / a.toReal : ℝ) : ℂ)) / d := by
    rw [eq_div_iff hd, mul_comm]
    exact hTOd
  have e2 : T' = (κ' : ℂ) * (P₀ * ((u.toReal / a'.toReal : ℝ) : ℂ)) / d' := by
    rw [eq_div_iff hd', mul_comm]
    exact hTOd'
  rw [e1, e2]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * κ * κ' * P₀ * u.toReal * hkeyC

end Matching

end Langlands.TraceFormula
