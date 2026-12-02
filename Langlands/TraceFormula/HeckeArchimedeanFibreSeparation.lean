import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationStatement

/-!
# Separation by Hecke eigenvalues and archimedean characters together

Let `c i` be complex coefficients indexed by a family of automorphic data, each consisting
of algebra characters `χ i x` of local Hecke algebras `R x` (for `x` in a set `W` of places)
and of an irreducible unitary representation `σ i` of `GL_n(F ⊗ ℝ)` with integrated
operators `A i f`. Suppose that for every archimedean test function `f`, every finite set
`T ⊆ W` and every choice of Hecke elements `h x`, the family
`c i · tr (A i f) · ∏_{x ∈ T} χ i x (h x)` has sum zero. If the Hecke characters are
uniformly bounded and closed under complex conjugation, then on every fibre of the data,
the indices `i` with `χ i = χ i₀` and `σ i` unitarily equivalent to `σ i₀`, the
coefficients have sum zero.

`heckeArchimedeanFibreSeparation` proves this from the proved theorem
`boundedCharacterSeparation` and the statement
`ArchimedeanUnitaryCharacterSeparationStatement`, which it takes as a hypothesis.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory

universe uF uι uH v w

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open ArchimedeanUnitary

/-- Fibres of a family of Hecke characters and archimedean representations have
coefficient sum zero when all product tests vanish. For every archimedean test function
`f`, the summable family `c i · tr (A i f)` passes through `boundedCharacterSeparation`, and
its sum over the Hecke fibre of `i₀` is zero; the archimedean separation statement, applied
on that fibre with `c₀ = 0` and `π = σ i₀`, then gives sum zero over the indices whose
representation `σ i` is unitarily equivalent to `σ i₀`. -/
theorem heckeArchimedeanFibreSeparation
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{uF, uι, uH, uH})
    {F : Type uF} [Field F] [NumberField F] {n : ℕ}
    [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
    (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]
    {ι : Type uι} {W : Type v} {R : W → Type w} [∀ x, Semiring (R x)]
    [∀ x, Algebra ℂ (R x)] (χ : ι → (x : W) → (R x →ₐ[ℂ] ℂ))
    (H : ι → Type uH) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (σ : (i : ι) → InfiniteAdelicGL F n →* (H i →L[ℂ] H i))
    (A : (i : ι) → SmoothCompactKernel F n → (H i →L[ℂ] H i)) (c : ι → ℂ)
    (hσ : ∀ i, IsIrreducibleUnitaryRepresentation (σ i))
    (hA : ∀ i f, IsIntegratedOperator μ (σ i) f (A i f))
    (hbound : ∀ (x : W) (h : R x), ∃ C : ℝ, ∀ i, ‖χ i x h‖ ≤ C)
    (hconj : ∀ (x : W) (h : R x), ∃ h' : R x, ∀ i, χ i x h' = starRingEnd ℂ (χ i x h))
    (hsum : ∀ (f : SmoothCompactKernel F n) (T : Finset W) (h : (x : W) → R x),
      HasSum (fun i => c i * operatorTrace (A i f) * ∏ x ∈ T, χ i x (h x)) 0)
    (i₀ : ι) :
    HasSum (fun i : {i : ι // (∀ x, χ i x = χ i₀ x) ∧ UnitarilyEquivalent (σ i) (σ i₀)} =>
      c i) 0 := by
  -- the Hecke fibre of `i₀`
  let ιχ : Type uι := {i : ι // ∀ x, χ i x = χ i₀ x}
  have hfibre : ∀ f : SmoothCompactKernel F n,
      HasSum (fun i : ιχ => c i.val * operatorTrace (A i.val f))
        ((0 : ℂ) * operatorTrace (A i₀ f)) := by
    intro f
    rw [zero_mul]
    have hsummable : Summable (fun i => c i * operatorTrace (A i f)) := by
      have h0 := hsum f ∅ (fun _ => 0)
      simp only [Finset.prod_empty, mul_one] at h0
      exact h0.summable
    refine boundedCharacterSeparation ι W R χ (fun i => c i * operatorTrace (A i f))
      hsummable hbound hconj ?_ i₀
    intro T h
    simpa [mul_assoc] using hsum f T h
  obtain ⟨hzero, -⟩ := harch F n μ ιχ (fun i => H i.val) (fun i => σ i.val)
    (fun i => A i.val) (H i₀) (σ i₀) (A i₀) (fun i => c i.val) 0
    (fun i => hσ i.val) (fun i => hA i.val) (hσ i₀) (hA i₀) hfibre
  -- reindex the double subtype as a subtype of `ι`
  let e : {i : ι // (∀ x, χ i x = χ i₀ x) ∧ UnitarilyEquivalent (σ i) (σ i₀)} ≃
      {i : ιχ // UnitarilyEquivalent (σ i.val) (σ i₀)} :=
    { toFun := fun i => ⟨⟨i.val, i.2.1⟩, i.2.2⟩
      invFun := fun i => ⟨i.val.val, i.val.2, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.hasSum_iff (f := fun i => c i.val.val)).mpr hzero

/-- The Hilbert space structures of a family indexed by a disjoint union. -/
@[instance_reducible]
private def sumElimNormedAddCommGroup {I J : Type uι} (H₁ : I → Type uH) (H₂ : J → Type uH)
    [∀ i, NormedAddCommGroup (H₁ i)] [∀ j, NormedAddCommGroup (H₂ j)] :
    ∀ k, NormedAddCommGroup (Sum.elim H₁ H₂ k)
  | .inl i => inferInstanceAs (NormedAddCommGroup (H₁ i))
  | .inr j => inferInstanceAs (NormedAddCommGroup (H₂ j))

attribute [local instance] sumElimNormedAddCommGroup

@[instance_reducible]
private def sumElimInnerProductSpace {I J : Type uι} (H₁ : I → Type uH) (H₂ : J → Type uH)
    [∀ i, NormedAddCommGroup (H₁ i)] [∀ j, NormedAddCommGroup (H₂ j)]
    [∀ i, InnerProductSpace ℂ (H₁ i)] [∀ j, InnerProductSpace ℂ (H₂ j)] :
    ∀ k, InnerProductSpace ℂ (Sum.elim H₁ H₂ k)
  | .inl i => inferInstanceAs (InnerProductSpace ℂ (H₁ i))
  | .inr j => inferInstanceAs (InnerProductSpace ℂ (H₂ j))

attribute [local instance] sumElimInnerProductSpace

private theorem sumElimCompleteSpace {I J : Type uι} (H₁ : I → Type uH) (H₂ : J → Type uH)
    [∀ i, NormedAddCommGroup (H₁ i)] [∀ j, NormedAddCommGroup (H₂ j)]
    [∀ i, CompleteSpace (H₁ i)] [∀ j, CompleteSpace (H₂ j)] :
    ∀ k, CompleteSpace (Sum.elim H₁ H₂ k)
  | .inl i => inferInstanceAs (CompleteSpace (H₁ i))
  | .inr j => inferInstanceAs (CompleteSpace (H₂ j))

attribute [local instance] sumElimCompleteSpace

/-- **Fibres of two families with equal sums have equal coefficient sums.** Let two families
of Hecke characters and irreducible unitary archimedean representations, indexed by `I` and
by `J`, have the same sum of `c · tr (A f) · ∏_{x ∈ T} χ x (h x)` for all archimedean tests
`f`, finite sets `T` and Hecke elements `h`. Then for every `i₀ : I` the coefficients of the
members of the first family with the Hecke characters and the archimedean class of `i₀` and
the coefficients of the members of the second family with the same data have the same sum.
This is `heckeArchimedeanFibreSeparation` for the disjoint union of the two families, the
coefficients of the second family taken with the opposite sign. -/
theorem heckeArchimedeanFibreSeparation_two
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{uF, uι, uH, uH})
    {F : Type uF} [Field F] [NumberField F] {n : ℕ}
    [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
    (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]
    {I J : Type uι} {W : Type v} {R : W → Type w} [∀ x, Semiring (R x)]
    [∀ x, Algebra ℂ (R x)]
    (χ₁ : I → (x : W) → (R x →ₐ[ℂ] ℂ)) (χ₂ : J → (x : W) → (R x →ₐ[ℂ] ℂ))
    (H₁ : I → Type uH) [∀ i, NormedAddCommGroup (H₁ i)] [∀ i, InnerProductSpace ℂ (H₁ i)]
    [∀ i, CompleteSpace (H₁ i)]
    (H₂ : J → Type uH) [∀ j, NormedAddCommGroup (H₂ j)] [∀ j, InnerProductSpace ℂ (H₂ j)]
    [∀ j, CompleteSpace (H₂ j)]
    (σ₁ : (i : I) → InfiniteAdelicGL F n →* (H₁ i →L[ℂ] H₁ i))
    (σ₂ : (j : J) → InfiniteAdelicGL F n →* (H₂ j →L[ℂ] H₂ j))
    (A₁ : (i : I) → SmoothCompactKernel F n → (H₁ i →L[ℂ] H₁ i))
    (A₂ : (j : J) → SmoothCompactKernel F n → (H₂ j →L[ℂ] H₂ j))
    (c₁ : I → ℂ) (c₂ : J → ℂ)
    (hσ₁ : ∀ i, IsIrreducibleUnitaryRepresentation (σ₁ i))
    (hσ₂ : ∀ j, IsIrreducibleUnitaryRepresentation (σ₂ j))
    (hA₁ : ∀ i f, IsIntegratedOperator μ (σ₁ i) f (A₁ i f))
    (hA₂ : ∀ j f, IsIntegratedOperator μ (σ₂ j) f (A₂ j f))
    (hbound₁ : ∀ (x : W) (h : R x), ∃ C : ℝ, ∀ i, ‖χ₁ i x h‖ ≤ C)
    (hbound₂ : ∀ (x : W) (h : R x), ∃ C : ℝ, ∀ j, ‖χ₂ j x h‖ ≤ C)
    (hconj : ∀ (x : W) (h : R x), ∃ h' : R x,
      (∀ i, χ₁ i x h' = starRingEnd ℂ (χ₁ i x h)) ∧
        ∀ j, χ₂ j x h' = starRingEnd ℂ (χ₂ j x h))
    (hsum : ∀ (f : SmoothCompactKernel F n) (T : Finset W) (h : (x : W) → R x), ∃ t : ℂ,
      HasSum (fun i => c₁ i * operatorTrace (A₁ i f) * ∏ x ∈ T, χ₁ i x (h x)) t ∧
        HasSum (fun j => c₂ j * operatorTrace (A₂ j f) * ∏ x ∈ T, χ₂ j x (h x)) t)
    (i₀ : I) :
    ∃ s : ℂ,
      HasSum (fun i : {i : I // (∀ x, χ₁ i x = χ₁ i₀ x) ∧
        UnitarilyEquivalent (σ₁ i) (σ₁ i₀)} => c₁ i) s ∧
      HasSum (fun j : {j : J // (∀ x, χ₂ j x = χ₁ i₀ x) ∧
        UnitarilyEquivalent (σ₂ j) (σ₁ i₀)} => c₂ j) s := by
  let σ : (k : I ⊕ J) → InfiniteAdelicGL F n →* (Sum.elim H₁ H₂ k →L[ℂ] Sum.elim H₁ H₂ k) :=
    fun k => match k with
      | .inl i => σ₁ i
      | .inr j => σ₂ j
  let A : (k : I ⊕ J) → SmoothCompactKernel F n →
      (Sum.elim H₁ H₂ k →L[ℂ] Sum.elim H₁ H₂ k) :=
    fun k => match k with
      | .inl i => A₁ i
      | .inr j => A₂ j
  let χ : I ⊕ J → (x : W) → (R x →ₐ[ℂ] ℂ) := Sum.elim χ₁ χ₂
  let c : I ⊕ J → ℂ := Sum.elim c₁ fun j => -c₂ j
  have hσ : ∀ k, IsIrreducibleUnitaryRepresentation (σ k) := by
    rintro (i | j)
    · exact hσ₁ i
    · exact hσ₂ j
  have hA : ∀ k f, IsIntegratedOperator μ (σ k) f (A k f) := by
    rintro (i | j) f
    · exact hA₁ i f
    · exact hA₂ j f
  have hbound : ∀ (x : W) (h : R x), ∃ C : ℝ, ∀ k, ‖χ k x h‖ ≤ C := by
    intro x h
    obtain ⟨C₁, hC₁⟩ := hbound₁ x h
    obtain ⟨C₂, hC₂⟩ := hbound₂ x h
    refine ⟨max C₁ C₂, ?_⟩
    rintro (i | j)
    · exact (hC₁ i).trans (le_max_left _ _)
    · exact (hC₂ j).trans (le_max_right _ _)
  have hconj' : ∀ (x : W) (h : R x), ∃ h' : R x, ∀ k, χ k x h' = starRingEnd ℂ (χ k x h) := by
    intro x h
    obtain ⟨h', h1, h2⟩ := hconj x h
    refine ⟨h', ?_⟩
    rintro (i | j)
    · exact h1 i
    · exact h2 j
  have hsum' : ∀ (f : SmoothCompactKernel F n) (T : Finset W) (h : (x : W) → R x),
      HasSum (fun k => c k * operatorTrace (A k f) * ∏ x ∈ T, χ k x (h x)) 0 := by
    intro f T h
    obtain ⟨t, h1, h2⟩ := hsum f T h
    have h2' : HasSum (fun j => -c₂ j * operatorTrace (A₂ j f) * ∏ x ∈ T, χ₂ j x (h x))
        (-t) := by
      simpa only [neg_mul] using h2.neg
    have h12 := HasSum.sum
      (f := fun k => c k * operatorTrace (A k f) * ∏ x ∈ T, χ k x (h x)) h1 h2'
    rwa [add_neg_cancel] at h12
  have key := heckeArchimedeanFibreSeparation harch μ χ (Sum.elim H₁ H₂) σ A c hσ hA hbound
    hconj' hsum' (Sum.inl i₀)
  let p : I ⊕ J → Prop := fun k =>
    (∀ x, χ k x = χ₁ i₀ x) ∧ UnitarilyEquivalent (σ k) (σ₁ i₀)
  have key' : HasSum ((fun k : {k : I ⊕ J // p k} => c k.1) ∘
      (Equiv.subtypeSum (p := p)).symm) 0 :=
    ((Equiv.subtypeSum (p := p)).symm.hasSum_iff
      (f := fun k : {k : I ⊕ J // p k} => c k.1)).mpr key
  have hs₁ := (key'.summable.comp_injective Sum.inl_injective).hasSum
  have hs₂ := (key'.summable.comp_injective Sum.inr_injective).hasSum
  have h0 := (HasSum.sum hs₁ hs₂).unique key'
  have hs₂' : HasSum (fun j : {j : J // p (Sum.inr j)} => -c₂ j.1) _ := hs₂
  have hs₂'' := hs₂'.neg
  simp only [neg_neg] at hs₂''
  refine ⟨_, hs₁, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h0]
  exact hs₂''

end Langlands.TraceFormula
