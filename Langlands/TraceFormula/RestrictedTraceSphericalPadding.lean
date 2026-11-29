import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Complex.Basic

/-! # Padding a restricted trace factorization with unit tests -/

noncomputable section

open scoped BigOperators

namespace Langlands.TraceFormula.RestrictedPadding

universe uι uA uX uT uH

variable {ι : Type uι} [DecidableEq ι] {A : Type uA} {X : ι → Type uX} {T : ι → Type uT}

/-- The restricted test function on a global object `A` with local coordinates `coord p`:
a weight `w`, the product of the local tests at the places of a finite set, and the
indicator of the points whose coordinates outside that set lie in the sets `U v`. -/
def restrictedTest (coord : ∀ p, A → X p) (U : ∀ p, Set (X p)) (ev : ∀ p, T p → X p → ℂ)
    (w : A → ℂ) (places : Finset ι) (fs : ∀ p : places, T p.1) : A → ℂ := fun g =>
  w g * (∏ p : places, ev p.1 (fs p) (coord p.1 g)) *
    Set.indicator {g' : A | ∀ v : ι, v ∉ places → coord v g' ∈ U v} (fun _ => (1 : ℂ)) g

/-- Extend a family of local tests on a finite set of places to a second finite set by a
default family. -/
def padFamily (dflt : ∀ p, T p) (places places' : Finset ι) (fs : ∀ p : places, T p.1) :
    ∀ p : places', T p.1 := fun p =>
  if h : p.1 ∈ places then fs ⟨p.1, h⟩ else dflt p.1

private theorem prod_coe_eq (places : Finset ι) (fs : ∀ p : places, T p.1)
    (G : ∀ p, T p → ℂ) (d : ι → ℂ) :
    ∏ p : places, G p.1 (fs p) =
      ∏ p ∈ places, (if h : p ∈ places then G p (fs ⟨p, h⟩) else d p) := by
  rw [← Finset.prod_coe_sort places (fun p => if h : p ∈ places then G p (fs ⟨p, h⟩) else d p)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true p.2)]

/-- The product of local values of a padded family splits into the product over the
original places and the product of the default values at the added places. -/
theorem prod_padFamily {places places' : Finset ι} (hsub : places ⊆ places')
    (G : ∀ p, T p → ℂ) (dflt : ∀ p, T p) (fs : ∀ p : places, T p.1) :
    ∏ p : places', G p.1 (padFamily dflt places places' fs p) =
      (∏ p : places, G p.1 (fs p)) * ∏ p ∈ places' \ places, G p (dflt p) := by
  have h₁ : ∏ p : places', G p.1 (padFamily dflt places places' fs p) =
      ∏ p ∈ places', (if h : p ∈ places then G p (fs ⟨p, h⟩) else G p (dflt p)) := by
    rw [← Finset.prod_coe_sort places'
      (fun p => if h : p ∈ places then G p (fs ⟨p, h⟩) else G p (dflt p))]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold padFamily
    split_ifs <;> rfl
  rw [h₁, ← Finset.prod_sdiff hsub, mul_comm, ← prod_coe_eq places fs G fun p => G p (dflt p)]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [dite_eq_right_of_eq_false (eq_false (Finset.mem_sdiff.mp hp).2)]

/-- Adding places whose local test is the indicator of `U p` does not change the
restricted test function. -/
theorem restrictedTest_padFamily (coord : ∀ p, A → X p) (U : ∀ p, Set (X p))
    (ev : ∀ p, T p → X p → ℂ) (w : A → ℂ) (dflt : ∀ p, T p)
    (hunit : ∀ p x, ev p (dflt p) x = Set.indicator (U p) (fun _ => (1 : ℂ)) x)
    {places places' : Finset ι} (hsub : places ⊆ places') (fs : ∀ p : places, T p.1) :
    restrictedTest coord U ev w places' (padFamily dflt places places' fs) =
      restrictedTest coord U ev w places fs := by
  funext g
  unfold restrictedTest
  rw [show (∏ p : places', ev p.1 (padFamily dflt places places' fs p) (coord p.1 g)) = _ from
    prod_padFamily hsub (fun p t => ev p t (coord p g)) dflt fs]
  by_cases hall : ∀ v : ι, v ∉ places → coord v g ∈ U v
  · have hmem : g ∈ {g' : A | ∀ v : ι, v ∉ places → coord v g' ∈ U v} := hall
    have hmem' : g ∈ {g' : A | ∀ v : ι, v ∉ places' → coord v g' ∈ U v} :=
      fun v hv => hall v fun h => hv (hsub h)
    have hone : ∏ p ∈ places' \ places, ev p (dflt p) (coord p g) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      rw [hunit, Set.indicator_of_mem (hall p (Finset.mem_sdiff.mp hp).2)]
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hone]
    ring
  · have hnot : g ∉ {g' : A | ∀ v : ι, v ∉ places → coord v g' ∈ U v} := hall
    rw [Set.indicator_of_notMem hnot, mul_zero]
    obtain ⟨v, hv⟩ := not_forall.mp hall
    obtain ⟨hv, hvU⟩ := Classical.not_imp.mp hv
    by_cases hv' : v ∈ places'
    · have hzero : ∏ p ∈ places' \ places, ev p (dflt p) (coord p g) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hv', hv⟩)
          (by rw [hunit, Set.indicator_of_notMem hvU])
      rw [hzero, mul_zero, mul_zero, zero_mul]
    · have hnot' : g ∉ {g' : A | ∀ v : ι, v ∉ places' → coord v g' ∈ U v} :=
        fun h => hvU (h v hv')
      rw [Set.indicator_of_notMem hnot', mul_zero]

/-- A trace formula valid for the finite sets of places containing an exceptional set
extends to every finite set of places, with the unit traces at the missing
exceptional places as additional factors. -/
theorem restrictedTrace_pad (coord : ∀ p, A → X p) (U : ∀ p, Set (X p))
    (ev : ∀ p, T p → X p → ℂ) (w : A → ℂ) (dflt : ∀ p, T p)
    (hunit : ∀ p x, ev p (dflt p) x = Set.indicator (U p) (fun _ => (1 : ℂ)) x)
    (Q : (A → ℂ) → ℂ → Prop) (D : ∀ p, T p → ℂ) (Ebad : Finset ι) (c : ℂ)
    (hQ : ∀ places : Finset ι, Ebad ⊆ places → ∀ fs : ∀ p : places, T p.1,
      Q (restrictedTest coord U ev w places fs) (c * ∏ p : places, D p.1 (fs p)))
    (places : Finset ι) (fs : ∀ p : places, T p.1) :
    Q (restrictedTest coord U ev w places fs)
      (c * (∏ p : places, D p.1 (fs p)) * ∏ p ∈ Ebad \ places, D p (dflt p)) := by
  have h := hQ (places ∪ Ebad) Finset.subset_union_right
    (padFamily dflt places (places ∪ Ebad) fs)
  rw [restrictedTest_padFamily coord U ev w dflt hunit Finset.subset_union_left fs,
    prod_padFamily Finset.subset_union_left D dflt fs, Finset.union_sdiff_left] at h
  rwa [mul_assoc]

/-- Uniform spherical weights of a restricted trace factorization. Fix a finite set `B`
of places. If the unit trace at `p` is `m p`, equal to one outside the exceptional set,
and the local trace of a spherical element `h` at a place outside `B` is `χ p h * m p`,
then for every finite set `S` disjoint from `B` the trace of the test with arbitrary
local tests on `B` and spherical elements on `S` is one coefficient, independent of
`S`, times the product of the scalars `χ p (h p)` over `S`. -/
def RestrictedTraceSphericalPaddingStatement : Prop :=
  ∀ (ι : Type uι) [DecidableEq ι] (A : Type uA) (X : ι → Type uX) (T : ι → Type uT)
    (coord : ∀ p, A → X p) (U : ∀ p, Set (X p)) (ev : ∀ p, T p → X p → ℂ) (w : A → ℂ)
    (dflt : ∀ p, T p),
    (∀ p x, ev p (dflt p) x = Set.indicator (U p) (fun _ => (1 : ℂ)) x) →
    ∀ (Q : (A → ℂ) → ℂ → Prop) (D : ∀ p, T p → ℂ) (Ebad : Finset ι) (c : ℂ),
    (∀ places : Finset ι, Ebad ⊆ places → ∀ fs : ∀ p : places, T p.1,
      Q (restrictedTest coord U ev w places fs) (c * ∏ p : places, D p.1 (fs p))) →
    ∀ (B : Finset ι) (m : ι → ℂ), (∀ p, D p (dflt p) = m p) → (∀ p, p ∉ Ebad → m p = 1) →
    ∀ (Hk : ι → Type uH) (emb : ∀ p, Hk p → T p) (χ : ∀ p, Hk p → ℂ),
    (∀ p, p ∉ B → ∀ h : Hk p, D p (emb p h) = χ p h * m p) →
    ∀ (S : Finset ι), Disjoint B S → ∀ (fs : ∀ p : B, T p.1) (h : ∀ p, Hk p),
      Q (restrictedTest coord U ev w (B ∪ S) (padFamily (fun p => emb p (h p)) B (B ∪ S) fs))
        (c * (∏ p ∈ Ebad \ B, m p) * (∏ p : B, D p.1 (fs p)) * ∏ p ∈ S, χ p (h p))

/-- Pad to the union with the exceptional set, then collect the unit traces at the
exceptional places outside `B`. -/
theorem restrictedTraceSphericalPadding :
    RestrictedTraceSphericalPaddingStatement.{uι, uA, uX, uT, uH} := by
  intro ι _ A X T coord U ev w dflt hunit Q D Ebad c hQ B m hm hm1 Hk emb χ hχ S hBS fs h
  have key := restrictedTrace_pad coord U ev w dflt hunit Q D Ebad c hQ (B ∪ S)
    (padFamily (fun p => emb p (h p)) B (B ∪ S) fs)
  have hprod : ∏ p : (B ∪ S : Finset ι), D p.1 (padFamily (fun p => emb p (h p)) B (B ∪ S) fs p) =
      (∏ p : B, D p.1 (fs p)) * ∏ p ∈ S, χ p (h p) * m p := by
    rw [prod_padFamily Finset.subset_union_left D (fun p => emb p (h p)) fs,
      Finset.union_sdiff_cancel_left hBS]
    congr 1
    exact Finset.prod_congr rfl fun p hp => hχ p (fun hB => Finset.disjoint_left.mp hBS hB hp) (h p)
  have hS : ∏ p ∈ S, m p = ∏ p ∈ S ∩ Ebad, m p :=
    (Finset.prod_subset Finset.inter_subset_left fun p hp hnp =>
      hm1 p fun hE => hnp (Finset.mem_inter.mpr ⟨hp, hE⟩)).symm
  have hsets : Ebad \ B = (Ebad \ (B ∪ S)) ∪ (S ∩ Ebad) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hE, hB⟩
      by_cases hpS : p ∈ S
      · exact Or.inr ⟨hpS, hE⟩
      · exact Or.inl ⟨hE, fun h' => h'.elim hB hpS⟩
    · rintro (⟨hE, hn⟩ | ⟨hpS, hE⟩)
      · exact ⟨hE, fun hB => hn (Or.inl hB)⟩
      · exact ⟨hE, fun hB => Finset.disjoint_left.mp hBS hB hpS⟩
  have hdisj : Disjoint (Ebad \ (B ∪ S)) (S ∩ Ebad) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right B (Finset.mem_inter.mp hp').1)
  have hE : ∏ p ∈ Ebad \ B, m p = (∏ p ∈ Ebad \ (B ∪ S), m p) * ∏ p ∈ S, m p := by
    rw [hsets, Finset.prod_union hdisj, hS]
  have hval : c * (∏ p ∈ Ebad \ B, m p) * (∏ p : B, D p.1 (fs p)) * ∏ p ∈ S, χ p (h p) =
      c * (∏ p : (B ∪ S : Finset ι),
        D p.1 (padFamily (fun p => emb p (h p)) B (B ∪ S) fs p)) *
        ∏ p ∈ Ebad \ (B ∪ S), D p (dflt p) := by
    rw [hprod, hE, Finset.prod_mul_distrib, Finset.prod_congr rfl fun p _ => hm p]
    ring
  rw [hval]
  exact key

end Langlands.TraceFormula.RestrictedPadding
