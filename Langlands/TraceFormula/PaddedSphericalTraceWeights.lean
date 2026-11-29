import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Trace weights under finite insertions of spherical tests -/

namespace Langlands.TraceFormula

universe u v w

variable {P : Type u} [DecidableEq P] (s : Finset P)

local notation "Tail" => {p : P // p ∉ s}

/-- Keep the tests at the fixed places, insert the new tests on the indicated part of
the complement, and use the local units everywhere else. -/
def paddedSphericalTests {B : P → Type v}
    (fixed unit : ∀ p, B p) {H : Tail → Type w}
    (spherical : ∀ p : Tail, H p → B p.1) (t : Finset Tail) (h : ∀ p, H p) :
    ∀ p, B p := fun p =>
  if hp : p ∈ s then fixed p
  else if (⟨p, hp⟩ : Tail) ∈ t then spherical ⟨p, hp⟩ (h ⟨p, hp⟩) else unit p

/-- A trace factored on the union of the original level, its own exceptional set and
the new spherical places is the trace with a unit tail times the new eigenvalues. -/
def PaddedSphericalTraceWeightsStatement
    {B : P → Type v} (fixed unit : ∀ p, B p) {H : Tail → Type w} [∀ p, One (H p)]
    (spherical : ∀ p : Tail, H p → B p.1) (χ : ∀ p : Tail, H p → ℂ)
    (e : Finset P) (D : ∀ p, B p → ℂ) (c : ℂ)
    (R : Finset Tail → (∀ p, H p) → ℂ) : Prop :=
  (∀ p ∉ s ∪ e, D p (unit p) = 1) →
  (∀ (p : Tail) (h : H p), D p.1 (spherical p h) = D p.1 (unit p.1) * χ p h) →
  (∀ t h, R t h =
    c * ∏ p ∈ s ∪ e ∪ t.map ⟨Subtype.val, Subtype.val_injective⟩,
      D p (paddedSphericalTests s fixed unit spherical t h p)) →
  ∀ t h, R t h = R ∅ (fun _ => 1) * ∏ p ∈ t, χ p (h p)

theorem paddedSphericalTraceWeights
    {B : P → Type v} (fixed unit : ∀ p, B p) {H : Tail → Type w} [∀ p, One (H p)]
    (spherical : ∀ p : Tail, H p → B p.1) (χ : ∀ p : Tail, H p → ℂ)
    (e : Finset P) (D : ∀ p, B p → ℂ) (c : ℂ)
    (R : Finset Tail → (∀ p, H p) → ℂ) :
    PaddedSphericalTraceWeightsStatement s fixed unit spherical χ e D c R := by
  intro hout hratio hR t h
  let μ (p : P) := if p ∈ s then D p (fixed p) else D p (unit p)
  let weight (p : P) : ℂ := if hp : p ∉ s then
    if (⟨p, hp⟩ : Tail) ∈ t then χ ⟨p, hp⟩ (h ⟨p, hp⟩) else 1
    else 1
  let t' := t.map (⟨Subtype.val, Subtype.val_injective⟩ : Tail ↪ P)
  have hpoint (p : P) :
      D p (paddedSphericalTests s fixed unit spherical t h p) = μ p * weight p := by
    by_cases hp : p ∈ s
    · simp [paddedSphericalTests, μ, weight, hp]
    · by_cases ht : (⟨p, hp⟩ : Tail) ∈ t
      · simpa only [paddedSphericalTests, dite_eq_right hp, ite_eq_left ht, μ, ite_eq_right hp,
          weight, dite_eq_left hp]
          using hratio ⟨p, hp⟩ (h ⟨p, hp⟩)
      · simp only [paddedSphericalTests, dite_eq_right hp, ite_eq_right ht, μ, ite_eq_right hp,
          weight, dite_eq_left hp,
          mul_one]
  have hbase : R ∅ (fun _ => 1) = c * ∏ p ∈ s ∪ e, μ p := by
    rw [hR, Finset.map_empty, Finset.union_empty]
    apply congrArg (c * ·)
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : p ∈ s <;> simp [paddedSphericalTests, μ, hp]
  have hμ : ∏ p ∈ s ∪ e ∪ t', μ p = ∏ p ∈ s ∪ e, μ p := by
    refine (Finset.prod_subset Finset.subset_union_left ?_).symm
    intro p _ hp
    have hps : p ∉ s := fun hs => hp (Finset.mem_union_left _ hs)
    simp only [μ, ite_eq_right hps, hout p hp]
  have hw : ∏ p ∈ s ∪ e ∪ t', weight p = ∏ p ∈ t, χ p (h p) := by
    calc
      _ = ∏ p ∈ t', weight p := by
        refine (Finset.prod_subset Finset.subset_union_right ?_).symm
        intro p _ hp
        by_cases hs : p ∈ s
        · simp only [weight, dite_eq_right (not_not.mpr hs)]
        · have ht : (⟨p, hs⟩ : Tail) ∉ t := fun ht =>
            hp (Finset.mem_map.mpr ⟨⟨p, hs⟩, ht, rfl⟩)
          simp only [weight, dite_eq_left hs, ite_eq_right ht]
      _ = _ := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun p hp => by
          simp only [Function.Embedding.coeFn_mk, weight, dite_eq_left p.2, Subtype.eta, ite_eq_left hp]
  rw [hR, hbase]
  simp only [hpoint, Finset.prod_mul_distrib]
  change c * ((∏ p ∈ s ∪ e ∪ t', μ p) * ∏ p ∈ s ∪ e ∪ t', weight p) = _
  rw [hμ, hw, mul_assoc]

/-- One vanishing local factor outside the fixed level kills the entire contribution,
whether that place carries its unit or an inserted test. -/
theorem paddedSphericalTrace_eq_zero_of_place
    {B : P → Type v} (fixed unit : ∀ p, B p) {H : Tail → Type w}
    (spherical : ∀ p : Tail, H p → B p.1) (e : Finset P) (D : ∀ p, B p → ℂ)
    (c R : ℂ) (t : Finset Tail) (h : ∀ p, H p)
    (hR : R = c * ∏ p ∈ s ∪ e ∪ t.map ⟨Subtype.val, Subtype.val_injective⟩,
      D p (paddedSphericalTests s fixed unit spherical t h p))
    (p : Tail) (hp : p.1 ∈ e) (hu : D p.1 (unit p.1) = 0)
    (hz : D p.1 (spherical p (h p)) = 0) : R = 0 := by
  have hp' := Finset.mem_union_left (t.map (⟨Subtype.val, Subtype.val_injective⟩ : Tail ↪ P))
    (Finset.mem_union_right s hp)
  have hzero : D p.1 (paddedSphericalTests s fixed unit spherical t h p.1) = 0 := by
    by_cases ht : p ∈ t
    · simpa only [paddedSphericalTests, dite_eq_right p.2, Subtype.eta, ite_eq_left ht] using hz
    · simpa only [paddedSphericalTests, dite_eq_right p.2, Subtype.eta, ite_eq_right ht] using hu
  rw [hR, Finset.prod_eq_zero hp' hzero, mul_zero]

/-- Zero contributions outside a chosen set of summands can be dropped
termwise from a summable spectral expansion. -/
theorem hasSum_restrict_summands {I : Type u} (A : Set I) {f : I → ℂ} {x : ℂ}
    (h : HasSum f x) (hz : ∀ i ∉ A, f i = 0) : HasSum (fun i : A => f i.1) x := by
  classical
  change HasSum (f ∘ (Subtype.val : A → I)) x
  rw [hasSum_subtype_iff_indicator]
  convert h using 1
  funext i
  by_cases hi : i ∈ A
  · exact Set.indicator_of_mem hi f
  · rw [Set.indicator_of_notMem hi, hz i hi]

end Langlands.TraceFormula
