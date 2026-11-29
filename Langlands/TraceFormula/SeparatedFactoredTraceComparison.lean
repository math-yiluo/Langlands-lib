import Langlands.TraceFormula.BoundedCharacterTraceComparison
import Mathlib.Data.Fintype.EquivFin

/-! # Factored trace comparison on a Hecke character fibre -/

namespace Langlands.TraceFormula

universe uX uI uJ uV uH

/-- The indices whose entire family of Hecke characters equals the selected family. -/
abbrev HeckeCharacterFiber {I : Type*} {V : Type*} {H : V → Type*}
    [∀ v, Semiring (H v)] [∀ v, Algebra ℂ (H v)]
    (χ : I → (v : V) → H v →ₐ[ℂ] ℂ) (χ₀ : (v : V) → H v →ₐ[ℂ] ℂ) :=
  {i : I // ∀ v, χ i v = χ₀ v}

/-- A uniform comparison of Hecke-weighted trace sums separates the selected
twisted summand. Its nonzero factor can be divided out, giving ordinary
coefficients independent of the local test pair. -/
def SeparatedFactoredTraceComparisonStatement : Prop :=
  ∀ (X : Type uX) (I : Type uI) (J : Type uJ) (V : Type uV) (H : V → Type uH)
    [∀ v, Semiring (H v)] [∀ v, Algebra ℂ (H v)]
    (χ : I ⊕ J → (v : V) → H v →ₐ[ℂ] ℂ)
    (upper : I → X → ℂ) (lower : J → X → ℂ) (c : ℂ),
    (∀ (v : V) (h : H v), ∃ C : ℝ, ∀ i, ‖χ i v h‖ ≤ C) →
    (∀ (v : V) (h : H v), ∃ h' : H v, ∀ i, χ i v h' = starRingEnd ℂ (χ i v h)) →
    (∀ (x : X) (S : Finset V) (h : (v : V) → H v), ∃ A B : ℂ,
      HasSum (fun i => upper i x * ∏ v ∈ S, χ (.inl i) v (h v)) A ∧
      HasSum (fun j => lower j x * ∏ v ∈ S, χ (.inr j) v (h v)) B ∧ A = c * B) →
    ∀ i₀ : I, (∀ i : I, (∀ v, χ (.inl i) v = χ (.inl i₀) v) → i = i₀) →
    let F₀ := HeckeCharacterFiber (fun j => χ (.inr j)) (χ (.inl i₀))
    ∀ (a : ℂ) (b : F₀ → ℂ) (twisted : X → ℂ) (ordinary : F₀ → X → ℂ),
      a ≠ 0 →
      (∀ x, upper i₀ x = a * twisted x) →
      (∀ j : F₀, ∀ x, lower j.1 x = b j * ordinary j x) →
      ∀ x, HasSum (fun j : F₀ => (c / a * b j) * ordinary j x) (twisted x)

/-- Separate the fibre at each local test pair and use the same fixed factors
to divide the resulting identity for all pairs. -/
theorem separatedFactoredTraceComparison :
    SeparatedFactoredTraceComparisonStatement.{uX, uI, uJ, uV, uH} := by
  classical
  intro X I J V H _ _ χ upper lower c hbound hconj hcompare i₀ hi₀ F₀
    a b twisted ordinary ha htw hord x
  let iStar : HeckeCharacterFiber (fun i => χ (.inl i)) (χ (.inl i₀)) :=
    ⟨i₀, fun _ => rfl⟩
  have hleft :
      (∑' i : HeckeCharacterFiber (fun i => χ (.inl i)) (χ (.inl i₀)), upper i.1 x) =
        upper i₀ x := by
    apply tsum_eq_single iStar
    intro i hi
    exact (hi (Subtype.ext (hi₀ i.1 i.2))).elim
  have heq := boundedCharacterTraceComparison I J V H χ (fun i => upper i x)
    (fun j => lower j x) c hbound hconj (hcompare x) i₀
  change _ = c * ∑' j : F₀, lower j.1 x at heq
  rw [hleft, htw x] at heq
  obtain ⟨A, B, -, hB, -⟩ := hcompare x ∅ fun _ => 1
  simp only [Finset.prod_empty, mul_one] at hB
  have hsum : Summable (fun j : F₀ => lower j.1 x) := hB.summable.subtype _
  have hscaled := hsum.hasSum.mul_left (c / a)
  have hterm (j : F₀) : (c / a) * lower j.1 x = (c / a * b j) * ordinary j x := by
    rw [hord j x, mul_assoc]
  have htotal : (c / a) * (∑' j : F₀, lower j.1 x) = twisted x := by
    rw [div_eq_mul_inv, mul_comm c, mul_assoc, ← heq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  simpa only [hterm, htotal] using hscaled

/-- A finite index set for the ordinary trace sum gives an enumeration by `Fin k`
that serves every local test pair. -/
theorem exists_fin_trace_reindex {X : Type uX} {J : Type uJ} [Finite J]
    (a : J → ℂ) (twisted : X → ℂ) (ordinary : J → X → ℂ)
    (h : ∀ x, HasSum (fun j => a j * ordinary j x) (twisted x)) :
    ∃ (k : ℕ) (e : Fin k ≃ J), ∀ x, twisted x = ∑ i, a (e i) * ordinary (e i) x := by
  classical
  let _ := Fintype.ofFinite J
  let e := (Fintype.equivFin J).symm
  refine ⟨_, e, fun x => ?_⟩
  calc
    twisted x = ∑' j : J, a j * ordinary j x := (h x).tsum_eq.symm
    _ = ∑' i, a (e i) * ordinary (e i) x := (e.tsum_eq _).symm
    _ = ∑ i, a (e i) * ordinary (e i) x := tsum_fintype _

end Langlands.TraceFormula
