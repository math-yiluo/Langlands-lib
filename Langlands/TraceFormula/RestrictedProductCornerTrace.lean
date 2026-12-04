import Langlands.Representation.Character.SeparationProof
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Compact-open corner traces in restricted products -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.Character

open Hecke HarmonicAnalysis

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

/-- The test function underlying an element of a compact-open corner. -/
abbrev cornerTest (a : HeckeAlgebra.Corner μ K hK) : SchwartzBruhat G :=
  HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK a)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- With probability Haar on the level subgroup, the corner unit is its indicator. -/
theorem cornerTest_one_of_measure_eq_one (hμ : μ (K : Set G) = 1) :
    cornerTest μ K hK 1 = TestFunction.subgroupIndicator K hK := by
  ext x
  change HeckeAlgebra.normalizedIndicator μ K hK x = TestFunction.subgroupIndicator K hK x
  simp [HeckeAlgebra.normalizedIndicator_apply, Measure.real, hμ]

/-- The corner unit detects the dimension of the fixed space. -/
theorem distribution_cornerTest_one :
    distribution μ ρ hρ (cornerTest μ K hK 1) =
      (Module.finrank ℂ (fixedVectors ρ K.toSubgroup) : ℂ) := by
  have := hρ.2 K
  rw [CharacterSeparation.distribution_corner, map_one, LinearMap.trace_one]

/-- With no fixed vectors, every test in the corner has zero character. -/
theorem distribution_cornerTest_eq_zero
    (hdim : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 0)
    (a : HeckeAlgebra.Corner μ K hK) :
    distribution μ ρ hρ (cornerTest μ K hK a) = 0 := by
  have := hρ.2 K
  have : Subsingleton (fixedVectors ρ K.toSubgroup) := Module.finrank_zero_iff.mp hdim
  have h : cornerAction μ ρ hρ.1 K hK a = 0 := Subsingleton.elim _ _
  rw [CharacterSeparation.distribution_corner, h, map_zero]

/-- On a fixed line the trace equals the scalar action of the corner. -/
theorem distribution_cornerTest_eq_scalar
    (hdim : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    (a : HeckeAlgebra.Corner μ K hK) (c : ℂ)
    (ha : ∀ x, cornerAction μ ρ hρ.1 K hK a x = c • x) :
    distribution μ ρ hρ (cornerTest μ K hK a) = c := by
  have := hρ.2 K
  have h : cornerAction μ ρ hρ.1 K hK a = c • 1 := LinearMap.ext ha
  rw [CharacterSeparation.distribution_corner, h, map_smul, LinearMap.trace_one, hdim]
  simp

/-- Irreducible admissible representations with nonzero fixed vectors and equal
character on the corner are equivalent. -/
theorem nonempty_equiv_of_distribution_cornerTest_eq
    (hρi : ρ.IsIrreducible) (σ : Representation ℂ G W) (hσ : IsAdmissible σ)
    (hσi : σ.IsIrreducible) (a : fixedVectors ρ K.toSubgroup) (ha : (a : V) ≠ 0)
    (b : fixedVectors σ K.toSubgroup) (hb : (b : W) ≠ 0)
    (h : ∀ e : HeckeAlgebra.Corner μ K hK,
      distribution μ ρ hρ (cornerTest μ K hK e) =
        distribution μ σ hσ (cornerTest μ K hK e)) :
    Nonempty (ρ.Equiv σ) := by
  let _ := cornerModule μ ρ hρ.1 K hK
  let _ := cornerModule μ σ hσ.1 K hK
  have := cornerModule_isScalarTower μ ρ hρ.1 K hK
  have := cornerModule_isScalarTower μ σ hσ.1 K hK
  have := hρ.2 K
  have := hσ.2 K
  have hneρ : fixedVectors ρ K.toSubgroup ≠ ⊥ := fun h => ha ((Submodule.mem_bot ℂ).mp (h ▸ a.2))
  have hneσ : fixedVectors σ K.toSubgroup ≠ ⊥ := fun h => hb ((Submodule.mem_bot ℂ).mp (h ▸ b.2))
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ ρ hρ.1 K hK hρi hneρ
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ σ hσ.1 K hK hσi hneσ
  obtain ⟨φ⟩ := CharacterSeparation.nonempty_linearEquiv_of_trace_eq
    (A := HeckeAlgebra.Corner μ K hK)
    (M := fixedVectors ρ K.toSubgroup) (N := fixedVectors σ K.toSubgroup) fun e => by
      change LinearMap.trace ℂ _ (cornerAction μ ρ hρ.1 K hK e) =
        LinearMap.trace ℂ _ (cornerAction μ σ hσ.1 K hK e)
      simpa only [cornerTest, CharacterSeparation.distribution_corner] using h e
  have hφa : (φ a : W) ≠ 0 := fun h =>
    ha (congrArg Subtype.val (φ.map_eq_zero_iff.mp (Subtype.ext h)))
  refine nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK hρ.1 hρi hσ.1 hσi a (φ a) ha hφa ?_
  intro e
  have hφ : φ (cornerAction μ ρ hρ.1 K hK e a) = cornerAction μ σ hσ.1 K hK e (φ a) :=
    φ.map_smul e a
  rw [← hφ, φ.map_eq_zero_iff]

/-- For representations with a fixed line, equality of character traces on the corner
determines the isomorphism class. -/
theorem nonempty_equiv_of_distribution_cornerTest_eq_of_finrank_one
    (hρi : ρ.IsIrreducible) (σ : Representation ℂ G W) (hσ : IsAdmissible σ)
    (hσi : σ.IsIrreducible)
    (hρdim : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    (hσdim : Module.finrank ℂ (fixedVectors σ K.toSubgroup) = 1)
    (h : ∀ e : HeckeAlgebra.Corner μ K hK,
      distribution μ ρ hρ (cornerTest μ K hK e) =
        distribution μ σ hσ (cornerTest μ K hK e)) :
    Nonempty (ρ.Equiv σ) := by
  have : Nontrivial (fixedVectors ρ K.toSubgroup) := Module.nontrivial_of_finrank_eq_succ hρdim
  have : Nontrivial (fixedVectors σ K.toSubgroup) := Module.nontrivial_of_finrank_eq_succ hσdim
  obtain ⟨a, ha⟩ := exists_ne (0 : fixedVectors ρ K.toSubgroup)
  obtain ⟨b, hb⟩ := exists_ne (0 : fixedVectors σ K.toSubgroup)
  exact nonempty_equiv_of_distribution_cornerTest_eq μ K hK ρ hρ hρi σ hσ hσi
    a (fun h₀ => ha (Subtype.ext h₀)) b (fun h₀ => hb (Subtype.ext h₀)) h

end Langlands.Character

namespace Langlands.TraceFormula

open scoped Classical in
/-- Enlarging the displayed set of factors of a restricted product preserves its
value when the newly displayed factors are the omitted indicators. -/
theorem restrictedProduct_enlarge {ι : Type*} {S T : Finset ι} (hST : S ⊆ T)
    (q : ι → Prop) (base : ℂ) (a a' : ι → ℂ)
    (hS : ∀ i ∈ S, a' i = a i)
    (hnew : ∀ i ∈ T, i ∉ S → a' i = if q i then 1 else 0) :
    (if ∀ i ∉ T, q i then base * ∏ i ∈ T, a' i else 0) =
      (if ∀ i ∉ S, q i then base * ∏ i ∈ S, a i else 0) := by
  classical
  by_cases hs : ∀ i ∉ S, q i
  · have ht : ∀ i ∉ T, q i := fun i hi => hs i (fun hiS => hi (hST hiS))
    rw [ite_eq_left hs, ite_eq_left ht, ← Finset.prod_subset hST (fun i hi hiS => by
      rw [hnew i hi hiS, ite_eq_left (hs i hiS)])]
    exact congrArg (base * ·) (Finset.prod_congr rfl hS)
  · rw [ite_eq_right hs]
    by_cases ht : ∀ i ∉ T, q i
    · obtain ⟨i, hiS, hqi⟩ : ∃ i, i ∉ S ∧ ¬ q i := by simpa using hs
      have hi : i ∈ T := by_contra fun h => hqi (ht i h)
      rw [ite_eq_left ht, Finset.prod_eq_zero hi (by rw [hnew i hi hiS, ite_eq_right hqi]), mul_zero]
    · rw [ite_eq_right ht]

open scoped Classical in
/-- In a trace product, a summand ramified at any place outside `Ω` vanishes if the omitted
tests are probability indicators and the displayed tests outside `Ω` are in the corners.
The displayed corner traces of an everywhere spherical summand give its Hecke factors. -/
theorem restrictedTrace_cornerProduct {ι : Type*} [DecidableEq ι] (Ω T B : Finset ι)
    (hdisj : Disjoint Ω T) (d : ι → ℕ) (base : ℂ) (a χ a' : ι → ℂ)
    (hd : ∀ p ∉ Ω, d p ≤ 1) (hB : ∀ p ∉ B, d p = 1)
    (hΩ : ∀ p ∈ Ω, a' p = a p)
    (hT : ∀ p ∈ T, a' p = if d p = 1 then χ p else 0)
    (hnew : ∀ p ∈ B, p ∉ Ω ∪ T → a' p = (d p : ℂ)) :
    base * ∏ p ∈ Ω ∪ T ∪ B, a' p =
      if ∀ p ∉ Ω, d p = 1 then (base * ∏ p ∈ Ω, a p) * ∏ p ∈ T, χ p else 0 := by
  classical
  by_cases hall : ∀ p ∉ Ω, d p = 1
  · have hprodT : (∏ p ∈ T, a' p) = ∏ p ∈ T, χ p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT p hp, ite_eq_left (hall p (fun h => Finset.disjoint_left.mp hdisj h hp))]
    rw [ite_eq_left hall, ← Finset.prod_subset Finset.subset_union_left (fun p hp hnot => by
      rw [hnew p ((Finset.mem_union.mp hp).resolve_left hnot) hnot,
        hall p (fun h => hnot (Finset.mem_union_left _ h)), Nat.cast_one]),
      Finset.prod_union hdisj, hprodT, Finset.prod_congr rfl hΩ, mul_assoc]
  · rw [ite_eq_right hall]
    obtain ⟨p, hpΩ, hpnot⟩ : ∃ p, p ∉ Ω ∧ d p ≠ 1 := by simpa using hall
    have hpB : p ∈ B := by_contra fun h => hpnot (hB p h)
    have hzero : a' p = 0 := by
      by_cases hpT : p ∈ T
      · rw [hT p hpT, ite_eq_right hpnot]
      · have hb := hd p hpΩ
        have hp0 : d p = 0 := by omega
        rw [hnew p hpB (fun h => (Finset.mem_union.mp h).elim hpΩ hpT), hp0, Nat.cast_zero]
    rw [Finset.prod_eq_zero (Finset.mem_union_right (Ω ∪ T) hpB) hzero, mul_zero]

end Langlands.TraceFormula
