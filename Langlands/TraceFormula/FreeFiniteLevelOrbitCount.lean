import Langlands.Analysis.Local.QuotientInStages
import Langlands.TraceFormula.CompactOpenOrbitalIntegral

/-! # Weighted counts of free finite-level orbits -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.QuotientIntegration

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Λ : Subgroup G} [DiscreteTopology Λ]
  [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
  {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure (LeftQuotient Λ)}

/-- In the counting-normalized quotient by a discrete subgroup, a free orbit
of a compact open subgroup of mass one has mass one. The integral of an
invariant function supported on finitely many free orbits is its weighted count. -/
def FreeFiniteLevelOrbitCountStatement (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure (LeftQuotient Λ)) (K : OpenSubgroup G) (f : G → ℂ) : Prop :=
  have := ‹T2Space G›;
  have := ‹LocallyCompactSpace G›;
  have := ‹SecondCountableTopology G›;
  have := ‹DiscreteTopology Λ›;
  have := ‹BorelSpace (LeftQuotient Λ)›;
  IsCompatible Λ μ Measure.count ν →
  IsCompact (K : Set G) →
  μ (K : Set G) = 1 →
  ∀ (hleft : ∀ l : Λ, ∀ x, f ((l : G) * x) = f x),
    (∀ k : K, ∀ x, f (x * (k : G)) = f x) →
    (∀ x, f x ≠ 0 → ∀ l : Λ, x⁻¹ * (l : G) * x ∈ K → l = 1) →
    (support fun d : DoubleCoset.Quotient (Λ : Set G) (K : Set G) => f d.out).Finite →
    Integrable (descend Λ f hleft) ν ∧
      ∫ q, descend Λ f hleft q ∂ν =
        ∑ᶠ d : DoubleCoset.Quotient (Λ : Set G) (K : Set G), f d.out

theorem freeFiniteLevelOrbitCount (K : OpenSubgroup G) (f : G → ℂ) :
    FreeFiniteLevelOrbitCountStatement μ ν K f := by
  classical
  intro hν hK hμ hleft hright hfree hfinite
  let D := DoubleCoset.Quotient (Λ : Set G) (K : Set G)
  let value : D → ℂ := fun d => f d.out
  let orbit := compactOpenDoubleCoset Λ K
  let S := hfinite.toFinset
  have hvalue (x : G) : value (DoubleCoset.mk Λ K.toSubgroup x) = f x := by
    obtain ⟨l, hl, k, hk, hout⟩ := DoubleCoset.mk_out_eq_mul Λ K.toSubgroup x
    change f (DoubleCoset.mk Λ K.toSubgroup x).out = f x
    rw [hout, hright ⟨k, hk⟩, hleft ⟨l, hl⟩]
  have hdesc : descend Λ f hleft =
      fun q => ∑ d ∈ S, (orbit d).indicator (fun _ => value d) q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      let a := DoubleCoset.mk Λ K.toSubgroup x
      change f x = ∑ d ∈ S, (orbit d).indicator (fun _ => value d) (leftQuotientMap Λ x)
      simp only [Set.indicator_apply, orbit, leftQuotientMap_mem_compactOpenDoubleCoset]
      change f x = ∑ d ∈ S, if a = d then value d else 0
      rw [Finset.sum_ite_eq]
      by_cases ha : a ∈ S
      · rw [ite_eq_left ha, hvalue]
      · have hz : value a = 0 := by
          by_contra hn
          exact ha (hfinite.mem_toFinset.mpr hn)
        rw [ite_eq_right ha, ← hvalue x, hz]
  have hΛ : IsClosed (Λ : Set G) := Subgroup.isClosed_of_discreteTopology
  let : SecondCountableTopology Λ :=
    TopologicalSpace.Subtype.secondCountableTopology (Λ : Set G)
  let : (Measure.count : Measure Λ).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h => Measure.count_apply_lt_top.mpr h.finite_of_discrete
      open_pos := fun _ _ h => Measure.count_ne_zero h }
  have hmass (d : D) (hd : d ∈ S) : ν (orbit d) = 1 := by
    have hv : f d.out ≠ 0 := hfinite.mem_toFinset.mp hd
    have hstabilizer : {l : Λ | d.out⁻¹ * (l : G) * d.out ∈ K} = {1} := by
      ext l
      refine ⟨hfree d.out hv l, ?_⟩
      intro hl
      change d.out⁻¹ * (l : G) * d.out ∈ K
      simp [Set.mem_singleton_iff.mp hl]
    rw [show orbit d = orbit (DoubleCoset.mk Λ K.toSubgroup d.out) from
      congrArg orbit (DoubleCoset.out_eq' d).symm]
    rw [hν.measure_compactOpenDoubleCoset Λ μ Measure.count hΛ K hK ν d.out,
      hstabilizer, Measure.count_singleton, hμ, div_one]
  have hopen (d : D) : MeasurableSet (orbit d) :=
    (isOpen_compactOpenDoubleCoset Λ K d).measurableSet
  have hint (d : D) (hd : d ∈ S) :
      Integrable ((orbit d).indicator (fun _ => value d)) ν :=
    (integrableOn_const (by rw [hmass d hd]; exact ENNReal.one_ne_top)).integrable_indicator
      (hopen d)
  rw [hdesc]
  refine ⟨integrable_finsetSum S hint, ?_⟩
  rw [integral_finsetSum S hint, finsum_eq_sum _ hfinite]
  apply Finset.sum_congr rfl
  intro d hd
  rw [integral_indicator_const _ (hopen d), measureReal_def, hmass d hd,
    ENNReal.toReal_one, one_smul]

/-- Integrating a finite count of free level orbits in stages through a closed
subgroup yields its finite covolume times the integral over the larger quotient. -/
theorem finsum_freeFiniteLevelOrbits_eq_covolume_mul_integral
    {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [MeasurableSpace (LeftQuotient (Λ.subgroupOf H))]
    [BorelSpace (LeftQuotient (Λ.subgroupOf H))]
    {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
    {νH : Measure (LeftQuotient H)} {νΛH : Measure (LeftQuotient (Λ.subgroupOf H))}
    (hH : IsClosed (H : Set G)) (hΛH : Λ ≤ H)
    (hν : IsCompatible Λ μ Measure.count ν)
    (hνH : IsCompatible H μ μH νH)
    (hνΛH : IsCompatible (Λ.subgroupOf H) μH Measure.count νΛH) (hfin : νΛH univ ≠ ∞)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hμ : μ (K : Set G) = 1)
    (f : G → ℂ) (hfm : Measurable f) (hleft : ∀ h : H, ∀ x, f ((h : G) * x) = f x)
    (hright : ∀ k : K, ∀ x, f (x * (k : G)) = f x)
    (hfree : ∀ x, f x ≠ 0 → ∀ l : Λ, x⁻¹ * (l : G) * x ∈ K → l = 1)
    (hfinite : (support fun d : DoubleCoset.Quotient (Λ : Set G) (K : Set G) =>
      f d.out).Finite) :
    Integrable (descend H f hleft) νH ∧
      (∑ᶠ d : DoubleCoset.Quotient (Λ : Set G) (K : Set G), f d.out) =
        ((νΛH univ).toReal : ℂ) * ∫ q, descend H f hleft q ∂νH := by
  have hcount := freeFiniteLevelOrbitCount (μ := μ) (ν := ν) K f hν hK hμ
    (descend_invariant_of_le hΛH hleft) hright hfree hfinite
  have hstages := IsCompatible.integral_descend_stages hH hΛH hν hνH hνΛH hfin f hfm hleft
  exact ⟨hstages.1.mp hcount.1, hcount.2.symm.trans hstages.2⟩

end Langlands.QuotientIntegration
