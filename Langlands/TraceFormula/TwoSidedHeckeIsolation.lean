import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Logic.Equiv.Sum

/-! # Isolation of a Hecke class in an identity of two character expansions

Let `a i` (`i ∈ I`) and `b j` (`j ∈ J`) be summable complex families and `χ i x`, `χ' j x`
algebra characters of algebras `H x` (`x ∈ W`), uniformly bounded at each `x` and with a common
element realizing complex conjugation at each `x`. If for every finite `T ⊆ W` and every choice of
`h x ∈ H x` the two weighted sums `∑ a i ∏_{x ∈ T} χ i x (h x)` and `∑ b j ∏_{x ∈ T} χ' j x (h x)`
agree, then for every `j₀` the sums of `a` over `{i | χ i = χ' j₀}` and of `b` over
`{j | χ' j = χ' j₀}` agree (`hasSum_fibre_eq_of_hasSum_eq`).

This is the Library's `boundedCharacterSeparation` applied to the family `a` and `-b` on `I ⊕ J`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

universe u v w

/-- Two-sided form of `boundedCharacterSeparation`. -/
theorem hasSum_fibre_eq_of_hasSum_eq {I J : Type u} {W : Type v} {H : W → Type w}
    [∀ x, Semiring (H x)] [∀ x, Algebra ℂ (H x)]
    (χ : I → (x : W) → (H x →ₐ[ℂ] ℂ)) (χ' : J → (x : W) → (H x →ₐ[ℂ] ℂ))
    (a : I → ℂ) (b : J → ℂ) (ha : Summable a) (hb : Summable b)
    (hbound : ∀ (x : W) (h : H x), ∃ C : ℝ, (∀ i, ‖χ i x h‖ ≤ C) ∧ ∀ j, ‖χ' j x h‖ ≤ C)
    (hconj : ∀ (x : W) (h : H x), ∃ h' : H x,
      (∀ i, χ i x h' = starRingEnd ℂ (χ i x h)) ∧ ∀ j, χ' j x h' = starRingEnd ℂ (χ' j x h))
    (heq : ∀ (T : Finset W) (h : (x : W) → H x), ∃ s : ℂ,
      HasSum (fun i => a i * ∏ x ∈ T, χ i x (h x)) s ∧
        HasSum (fun j => b j * ∏ x ∈ T, χ' j x (h x)) s)
    (j₀ : J) :
    ∃ s : ℂ, HasSum (fun i : {i : I // ∀ x, χ i x = χ' j₀ x} => a i) s ∧
      HasSum (fun j : {j : J // ∀ x, χ' j x = χ' j₀ x} => b j) s := by
  classical
  let χc : I ⊕ J → (x : W) → (H x →ₐ[ℂ] ℂ) := Sum.elim χ χ'
  let c : I ⊕ J → ℂ := Sum.elim a (fun j => -b j)
  have hc : Summable c := by
    refine Summable.sum c ?_ ?_
    · exact ha
    · exact hb.neg
  have hboundc : ∀ (x : W) (h : H x), ∃ C : ℝ, ∀ k, ‖χc k x h‖ ≤ C := by
    intro x h
    obtain ⟨C, hCI, hCJ⟩ := hbound x h
    refine ⟨C, fun k => ?_⟩
    cases k with
    | inl i => exact hCI i
    | inr j => exact hCJ j
  have hconjc : ∀ (x : W) (h : H x), ∃ h' : H x, ∀ k, χc k x h' = starRingEnd ℂ (χc k x h) := by
    intro x h
    obtain ⟨h', hI, hJ⟩ := hconj x h
    refine ⟨h', fun k => ?_⟩
    cases k with
    | inl i => exact hI i
    | inr j => exact hJ j
  have hvanish : ∀ (T : Finset W) (h : (x : W) → H x),
      HasSum (fun k => c k * ∏ x ∈ T, χc k x (h x)) 0 := by
    intro T h
    obtain ⟨s, hsI, hsJ⟩ := heq T h
    have hsJ' : HasSum (fun j => -b j * ∏ x ∈ T, χ' j x (h x)) (-s) := by
      simpa only [neg_mul] using hsJ.neg
    have := HasSum.sum (f := fun k => c k * ∏ x ∈ T, χc k x (h x)) hsI hsJ'
    simpa using this
  have hsep := boundedCharacterSeparation (I ⊕ J) W H χc c hc hboundc hconjc hvanish (.inr j₀)
  -- split the fibre over `I ⊕ J`
  let e := Equiv.subtypeSum (p := fun k : I ⊕ J => ∀ x, χc k x = χc (.inr j₀) x)
  have hsep' := (e.symm.hasSum_iff
    (f := fun k : {k : I ⊕ J // ∀ x, χc k x = χc (.inr j₀) x} => c k)).mpr hsep
  have hsI : Summable (fun i : {i : I // ∀ x, χ i x = χ' j₀ x} => a i) :=
    ha.subtype {i | ∀ x, χ i x = χ' j₀ x}
  have hsJ : Summable (fun j : {j : J // ∀ x, χ' j x = χ' j₀ x} => b j) :=
    hb.subtype {j | ∀ x, χ' j x = χ' j₀ x}
  have hsplit := HasSum.sum
    (f := (fun k : {k : I ⊕ J // ∀ x, χc k x = χc (.inr j₀) x} => c k) ∘ e.symm)
    hsI.hasSum hsJ.hasSum.neg
  have h0 := hsplit.unique hsep'
  refine ⟨∑' i : {i : I // ∀ x, χ i x = χ' j₀ x}, a i, hsI.hasSum, ?_⟩
  have hab : (∑' i : {i : I // ∀ x, χ i x = χ' j₀ x}, a i) =
      ∑' j : {j : J // ∀ x, χ' j x = χ' j₀ x}, b j := by
    rw [← sub_eq_zero, sub_eq_add_neg]
    exact h0
  rw [hab]
  exact hsJ.hasSum

end Langlands.TraceFormula
