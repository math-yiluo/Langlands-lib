import Langlands.Stabilization.StandardModel.LevelSums

/-! # Applying the trace formula coefficients to each occurrence -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.StandardModel

open Coefficient LevelSums

universe u v w k r i

namespace LevelSums

private theorem collect {P E : Type*} [Fintype P] [DecidableEq E] (U : Finset E) (g : P → E)
    (c t : E → ℂ) (a : P → ℂ)
    (h : ∀ e, (if e ∈ U then t e else 0) = ∑ p with g p = e, a p) :
    ∑ e ∈ U, c e * t e = ∑ p, c (g p) * a p := by
  let V := U ∪ Finset.univ.image g
  have hV : ∀ p ∈ Finset.univ, g p ∈ V := fun p hp =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem g hp)
  calc
    _ = ∑ e ∈ V, c e * (if e ∈ U then t e else 0) := by
      simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      have he : V.filter (· ∈ U) = U := by ext; simp [V]
      rw [he]
    _ = ∑ e ∈ V, ∑ p with g p = e, c (g p) * a p := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to hV _

private theorem regularRows {W M : Type} [Fintype W] [Fintype M]
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ) :
    (∑ w : {w // d w ≠ 0}, (d w.val : ℂ)⁻¹ * unweighted r₀ ε a w.val) =
    ∑ w, WeylRegrouping.row d r₀ ε a w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => d w ≠ 0)]
  have hz : (∑ w : {w // ¬ d w ≠ 0}, WeylRegrouping.row d r₀ ε a w.val) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [WeylRegrouping.row, not_ne_iff.mp w.property]
  rw [hz, add_zero]
  exact Finset.sum_congr rfl fun w _ => (mul_assoc _ _ _).symm

private theorem properSum : Spectral.{u,v,k,r} := by
  intro F _ _ X _ _ V _ _ _ _ _ K H _ _ S J T f W M _ _ Y d r₀ ε a A
  let c := fun j : H.family.Pair => ((H.family.levi j.1).coefficient j.2.val : ℂ)
  let t := fun j : H.family.Pair => ∑' a : T, H.proper J f j a.val
  let b := fun p : Regular Y d => unweighted r₀ ε a p.2.2.val
  have hc : ∀ j, (if j ∈ Finset.univ then t j else 0) = ∑ p with A.toPair p = j, b p := by
    intro j
    rw [ite_eq_left (Finset.mem_univ j)]
    exact (A.trace j).tsum_eq
  change ∑ j, c j * t j = _
  rw [collect Finset.univ A.toPair c t b hc]
  calc
    _ = ∑ p : Regular Y d, (Nat.card (Y.Γ p.1) : ℂ)⁻¹ * ((d p.2.2.val : ℂ)⁻¹ * b p) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [c, LeviDatum.coefficient]
      rw [A.order p, A.determinant p]
      push_cast
      exact mul_assoc _ _ _
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [b]
      rw [← Finset.mul_sum]
      exact congrArg (_ * ·) (regularRows d r₀ ε a)

private theorem stableSum : Stable.{u,v,w,i} := by
  intro E U iota value L _ I _ Y _ B σ κ ε a
  have direct (v : E → ℂ) (A : StableAt U iota v L B σ κ ε a) :
      ∑ e ∈ U, iota e * v e = EndoscopicRegrouping.lifted B L σ κ ε a := by
    rw [collect U A.datum iota v (fun p => expected B σ ε a p.2.1) A.stable,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
    rw [A.coefficient]
    simp only [expected, mul_assoc]
  refine ⟨direct value, ?_⟩
  intro e₀ he hι m A
  rw [← direct _ A]
  have ht (e : E) : iota e * replace value e₀ m e =
      iota e * value e + (if e = e₀ then m - value e₀ else 0) := by
    by_cases h : e = e₀
    · simp [replace, h, hι]
    · simp [replace, h]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp [he]
  ring

end LevelSums

theorem levelSums : LevelSumsStatement.{u,v,w,k,r,i} := ⟨properSum, stableSum⟩

end Langlands.Stabilization.StandardModel
