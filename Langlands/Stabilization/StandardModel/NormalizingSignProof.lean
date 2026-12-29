import Langlands.Stabilization.StandardModel.NormalizingSign

/-! # Cancellation of dual pairs and the two root counts -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology
open Filter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage RootOrder SpectralSign

universe u v f

namespace NormalizingSign

variable {ι : Type} [Fintype ι] {Φ : Finset (ι → ℤ)} {w : Matrix ι ι ℤ}
    {P : Type v} [Group P] (B : Blocks P Φ w)

private def paired (j : Fin B.count) : ℂ :=
  if B.dual j = j then 1 else
    (-1 : ℂ) ^ total (B.standard j) (B.n j) *
      (coefficient (B.standard (B.dual j)) (B.n j) / coefficient (B.standard j) (B.n j))

private theorem cancel : ∏ j, paired B j = 1 := by
  refine Finset.prod_ninvolution B.dual ?_ ?_ (fun _ => Finset.mem_univ _) B.involutive
  · intro j
    by_cases hj : B.dual j = j
    · simp [hj, paired]
    have hn : B.dual (B.dual j) ≠ B.dual j := fun h => hj (h.symm.trans (B.involutive j))
    have he : total (B.standard (B.dual j)) (B.n j) = total (B.standard j) (B.n j) := by
      simp only [total, ← B.adjoint j]
    have hc (i : Fin B.count) : coefficient (B.standard i) (B.n j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => (B.standard i).nonzero _
    unfold paired
    rw [ite_eq_right hj, ite_eq_right hn, B.dimension, B.involutive j, he,
      mul_mul_mul_comm, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_mul,
      div_mul_div_comm, mul_comm, div_self (mul_ne_zero (hc _) (hc _))]
  · intro j hj he
    exact hj (by simp [paired, he])

private theorem central_sign (h : RootOrderStatement) (H : Inputs B)
    (j : Fin B.count) (hj : B.dual j = j) (hn : Even (B.n j)) :
    B.ε j (1 / 2) = if j ∈ minus B then -1 else 1 := by
  by_cases hs : SymplecticFactor (B.ρ j)
  · have h₁ := h.1 (B.standard j) (B.standard j) (B.n j) rfl
    have h₂ := h.2 _ _ (B.equation j hj) _ (B.positive j)
    have hc : coefficient (B.standard j) (B.n j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => (B.standard j).nonzero _
    rw [div_self hc, mul_one, neg_one_zpow_eq_ite] at h₁
    rw [ite_eq_left hn] at h₂
    have hy := tendsto_nhds_unique h₂ h₁
    split at hy <;> norm_num [minus, hj, hn, hs, hy, -one_div]
  · rw [H.orthogonal j hj hn hs]
    simp [minus, hj, hn, hs]

private def contribution (j : Fin B.count) : ℂ := paired B j *
  (if j ∈ minus B then -1 else 1) * (if j ∈ ordinary B then -1 else 1)

private theorem along (h : RootOrderStatement) (H : Inputs B) (j : Fin B.count) :
    Tendsto (fun z => ratio (B.standard j) (B.standard (B.dual j)) (B.n j) (B.slope (B.root j) * z))
      (𝓝[≠] 0) (𝓝 (contribution B j)) := by
  have hs : Tendsto (fun z : ℂ => B.slope (B.root j) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
          (B.slope (B.root j))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero (B.regular j) (show z ≠ 0 from hz)
  suffices hq : Tendsto (ratio (B.standard j) (B.standard (B.dual j)) (B.n j))
      (𝓝[≠] 0) (𝓝 (contribution B j)) from hq.comp hs
  by_cases hj : B.dual j = j
  · rw [hj]
    have hq := h.2 _ _ (B.equation j hj) _ (B.positive j)
    by_cases hn : Even (B.n j)
    · have hne : B.n j ≠ 1 := by intro he; simp [he] at hn
      rw [ite_eq_left hn, central_sign B h H j hj hn] at hq
      simpa only [contribution, paired, ite_eq_left hj, one_mul, ordinary, Finset.mem_filter,
        hne, false_and, and_false, ite_false, mul_one] using hq
    · by_cases he : B.n j = 1
      · rw [ite_eq_right hn, ite_eq_left he, H.pole j hj he] at hq
        by_cases hf : fixed B j <;> simpa [contribution, paired, minus, ordinary, hj, he, hf] using hq
      · simpa [contribution, paired, minus, ordinary, hj, hn, he] using hq
  · simpa [contribution, paired, minus, ordinary, hj] using
      h.1 (B.standard j) (B.standard (B.dual j)) (B.n j) (B.adjoint j)

private theorem product (h : RootOrderStatement) : Product.{v} := by
  intro P _ ι _ Φ w B H
  have ht := tendsto_finsetProd (f := fun j z =>
    ratio (B.standard j) (B.standard (B.dual j)) (B.n j) (B.slope (B.root j) * z))
    (a := contribution B) Finset.univ (fun j _ => along B h H j)
  have he (S : Finset (Fin B.count)) : (∏ j, if j ∈ S then (-1 : ℂ) else 1) = (-1) ^ S.card := by
    rw [← Finset.prod_filter, Finset.prod_const]
    simp
  simp only [contribution, Finset.prod_mul_distrib, cancel, one_mul, he] at ht
  exact ht

private theorem comparison (h : Product.{v}) (hs : SpectralSignStatement.{u,v,f}) :
    Comparison.{u,v,f} := by
  intro ha F _ _ W _ L P _ ψ A R s ι _ Φ Ψ w D B r H hm ho hr
  apply hs.2 ha R s Φ Ψ w D r
  have hc : (ordinary B).card = (inversions Ψ w).card := by
    simpa only [Set.ncard_coe_finset] using ho.ncard_eq
  have ha' : (minus B).card = ∑ α ∈ inversions Φ w, mult D α := by
    rw [Finset.card_eq_sum_card_fiberwise (f := B.root) (t := inversions Φ w)
      (fun {j} _ => B.inverted j)]
    exact Finset.sum_congr rfl hm
  rw [tendsto_nhds_unique hr (h B H), hc, ha', Finset.prod_pow_eq_pow_sum]
  simp [rootSign, inversions]

end NormalizingSign

theorem normalizingSign : NormalizingSignStatement.{u,v,f} := fun h =>
  ⟨NormalizingSign.product h, NormalizingSign.comparison (NormalizingSign.product h)⟩

end Langlands.Stabilization.StandardModel
