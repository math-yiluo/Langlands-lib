import Langlands.Analysis.CompactTestCompleteness
import Langlands.Analysis.TraceNormBoundsProof
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Finite diagonal sums for trace-class tests -/

noncomputable section
set_option autoImplicit false

open Set TopologicalSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Distributions InnerProductSpace

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace norm bounds the absolute diagonal on every finite orthonormal family,
with no completeness requirement on the family. -/
theorem sum_norm_diagonal_le {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {ι : Type*} (b : HilbertBasis ι ℂ H) {I : Type*} [Fintype I] {e : I → H}
    (he : Orthonormal ℂ e) : ∑ i, ‖⟪e i, T (e i)⟫_ℂ‖ ≤ traceNormIn b T := by
  classical
  obtain ⟨w, c, hw, hc⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  let j : I ↪ w := ⟨fun i => ⟨e i, hw (Set.mem_range_self i)⟩,
    fun _ _ h => he.linearIndependent.injective (congrArg Subtype.val h)⟩
  have hj (i : I) : c (j i) = e i := by rw [hc]; rfl
  have ht := traceNormBasisIndependence H T _ _ c b
  rw [← ht.2.2 (ht.1.mp hT)]
  refine le_trans ?_ ((traceNormBounds.{u,u,0,0,0} H w c T).1 hT).2.1
  have h := (operatorTraceBasis H T w c hT).1.sum_le_tsum (Finset.univ.map j)
    (fun i _ => norm_nonneg _)
  simpa only [Finset.sum_map, hj] using h

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Compacts E}

/-- On a set of vectors `P`, each test gives diagonals of one trace-class operator.
The representing operator need not be specified outside these diagonal entries. -/
def HasTraceDiagonals (P : H → Prop) (D : H → 𝓓_{K}(E, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ f : 𝓓_{K}(E, ℂ), ∃ T : H →L[ℂ] H, IsTraceClass T ∧
    ∀ y, P y → D y f = ⟪y, T y⟫_ℂ

/-- A single derivative order works for all finite orthonormal families on a fixed
compact support. The estimate is uniform in the size of the family. -/
theorem HasTraceDiagonals.bound {P : H → Prop} {D : H → 𝓓_{K}(E, ℂ) →L[ℂ] ℂ}
    (h : HasTraceDiagonals P D) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓓_{K}(E, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ m, ∀ x ∈ (K : Set E), ‖iteratedFDeriv ℝ k (f : E → ℂ) x‖ ≤ B) →
      ∀ (I : Type) [Fintype I] (e : I → H), Orthonormal ℂ e → (∀ i, P (e i)) →
        ‖∑ i, D (e i) f‖ ≤ C * B := by
  classical
  let J := Σ n : ℕ, {e : Fin n → H // Orthonormal ℂ e ∧ ∀ i, P (e i)}
  let L (z : J) : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := ∑ i, D (z.2.val i)
  let q (z : J) := (normSeminorm ℂ ℂ).comp (L z).toLinearMap
  have hq (z : J) : Continuous (q z) := continuous_norm.comp (L z).continuous
  have he (z : J) (f : 𝓓_{K}(E, ℂ)) : q z f = ‖∑ i, D (z.2.val i) f‖ := by
    change ‖L z f‖ = _
    simp [L]
  have hbdd : BddAbove (range q) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨T, hT, hD⟩ := h f
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
    refine ⟨traceNormIn b T, ?_⟩
    rintro _ ⟨z, rfl⟩
    change q z f ≤ _
    rw [he]
    simp_rw [fun i => hD _ (z.2.property.2 i)]
    exact (norm_sum_le _ _).trans (sum_norm_diagonal_le hT b z.2.property.1)
  let : BaireSpace 𝓓_{K}(E, ℂ) := baireSpace_compactSmoothTests K
  have hcont : Continuous ((iSup q : Seminorm ℂ 𝓓_{K}(E, ℂ)) : 𝓓_{K}(E, ℂ) → ℝ) := by
    rw [Seminorm.coe_iSup_eq hbdd]
    exact Seminorm.continuous_iSup q hq hbdd
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) (iSup q) hcont
  refine ⟨s.sup id, C, C.coe_nonneg, ?_⟩
  intro f B hB hf I _ e ho hp
  let a := (Fintype.equivFin I).symm
  let z : J := ⟨Fintype.card I, e ∘ a, ho.comp a a.injective, fun i => hp (a i)⟩
  have hz : q z f = ‖∑ i, D (e i) f‖ := by
    rw [he]
    exact congrArg norm (a.sum_comp (fun i => D (e i) f))
  rw [← hz]
  have hle : q z f ≤ (iSup q) f := by
    rw [Seminorm.iSup_apply hbdd]
    exact le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd f) z
  exact hle.trans ((hC f).trans (mul_le_mul_of_nonneg_left
    (Seminorm.finset_sup_apply_le hB fun k hk =>
      (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hB k f).mpr
        (hf k (Finset.le_sup (f := id) hk))) C.coe_nonneg))

/-- Finite-order control of tests that detect each low-energy unit vector yields
polynomial growth of the size of any orthonormal system of such vectors. -/
theorem HasTraceDiagonals.polynomialBound {P : H → Prop} {D : H → 𝓓_{K}(E, ℂ) →L[ℂ] ℂ}
    (h : HasTraceDiagonals P D) (Low : ℝ → H → Prop)
    {c : ℝ} (hc : 0 < c) (a : ℕ)
    (hdet : ∀ m : ℕ, ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∃ f : 𝓓_{K}(E, ℂ),
      (∀ k ≤ m, ∀ x ∈ (K : Set E), ‖iteratedFDeriv ℝ k (f : E → ℂ) x‖ ≤ B * R ^ b) ∧
      ∀ y, P y → Low R y → ‖y‖ = 1 → c ≤ R ^ a * (D y f).re) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (I : Type) [Fintype I] (e : I → H),
      Orthonormal ℂ e → (∀ i, P (e i)) → (∀ i, Low R (e i)) →
      (Fintype.card I : ℝ) ≤ C * R ^ d := by
  obtain ⟨m, C, hC, hsum⟩ := h.bound
  obtain ⟨B, b, hB, htest⟩ := hdet m
  refine ⟨C * B / c, a + b, by positivity, ?_⟩
  intro R hR I _ e he hp hl
  obtain ⟨f, hf, hd⟩ := htest R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ = ∑ _i : I, c := by simp
    _ ≤ ∑ i, R ^ a * (D (e i) f).re := Finset.sum_le_sum fun i _ =>
      hd _ (hp i) (hl i) (he.norm_eq_one i)
    _ = R ^ a * (∑ i, D (e i) f).re := by rw [← Finset.mul_sum, Complex.re_sum]
    _ ≤ R ^ a * (C * (B * R ^ b)) := mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (hsum f _ (by positivity) hf I e he hp)) (by positivity)
    _ = _ := by rw [pow_add]; ring

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
