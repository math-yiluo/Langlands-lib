import Langlands.TraceFormula.FreeFiniteLevelOrbitCount

/-! # The cardinality of the supported level orbits -/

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

/-- The level orbits on which the test is nonzero, using the chosen
representative of each double coset. -/
def SupportedLevelOrbits (Λ : Subgroup G) (K : OpenSubgroup G) (f : G → ℂ) :=
  {d : DoubleCoset.Quotient (Λ : Set G) (K : Set G) // f d.out ≠ 0}

/-- For a zero-one test, any finite parametrization of the supported
free orbits has cardinality equal to a covolume times the quotient integral. -/
theorem card_supportedLevelOrbits_eq_covolume_mul_integral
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
    (hone : ∀ x, f x ≠ 0 → f x = 1)
    {X : Type*} [Finite X] (e : X ≃ SupportedLevelOrbits Λ K f) :
    Integrable (descend H f hleft) νH ∧
      (Nat.card X : ℂ) = ((νΛH univ).toReal : ℂ) * ∫ q, descend H f hleft q ∂νH := by
  classical
  let S := support fun d : DoubleCoset.Quotient (Λ : Set G) (K : Set G) => f d.out
  have hS : S.Finite := @Set.toFinite _ S (Finite.of_equiv X e)
  obtain ⟨hint, hsum⟩ := finsum_freeFiniteLevelOrbits_eq_covolume_mul_integral
    hH hΛH hν hνH hνΛH hfin K hK hμ f hfm hleft hright hfree hS
  refine ⟨hint, ?_⟩
  rw [← hsum, finsum_eq_sum _ hS, Nat.card_congr e]
  change (Nat.card S : ℂ) = _
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
  symm
  calc
    _ = ∑ _d ∈ hS.toFinset, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hone d.out (hS.mem_toFinset.mp hd)
    _ = _ := by simp

end Langlands.QuotientIntegration
