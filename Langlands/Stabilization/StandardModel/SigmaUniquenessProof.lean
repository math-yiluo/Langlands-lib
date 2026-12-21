import Langlands.Stabilization.StandardModel.SigmaData
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Injectivity of the elliptic expansion -/

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

variable {n : ℕ} {H : Subgroup (ComplexGL n)}

private def matrixSpan (A : Subgroup (ComplexGL n)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Units.val '' (A : Set (ComplexGL n)))

private theorem neutral_le_self (A : Subgroup (ComplexGL n)) : neutral A ≤ A := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

/-- Commuting with `s` cuts out a linear subspace that omits some matrix of `H`. -/
private theorem span_lt_of_cent_ne (hc : neutral H = H) (s : ComplexGL n)
    (hs : cent H s ≠ H) : matrixSpan (neutral (cent H s)) < matrixSpan H := by
  have hle : neutral (cent H s) ≤ cent H s := neutral_le_self _
  have hsub : cent H s ≤ H := le_trans inf_le_left (neutral_le_self H)
  refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (hle.trans hsub))) ?_
  intro h
  have hcomm : matrixSpan (neutral (cent H s)) ≤
      (Subalgebra.centralizer ℂ {s.val}).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr
    rintro _ rfl
    exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp (hle hx).2 s rfl)
  apply hs
  refine le_antisymm hsub ?_
  intro x hx
  refine ⟨hc.symm ▸ hx, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ rfl
  have hm : x.val ∈ matrixSpan H := Submodule.subset_span ⟨x, hx, rfl⟩
  exact Units.ext ((Subalgebra.mem_centralizer_iff ℂ).mp (hcomm (h hm)) _ rfl)

private theorem connected_order (hc : neutral H = H) : componentOrder H = 1 := by
  apply Subgroup.index_eq_one.mpr
  apply top_unique
  intro x _
  have hx : x.val ∈ neutral H := by rw [hc]; exact x.property
  obtain ⟨y, hy, he⟩ := hx
  have : y = x := Subtype.ext he
  exact this ▸ hy

private theorem cent_one_eq (hc : neutral H = H) : cent H 1 = H := by
  rw [cent, hc]
  apply inf_eq_left.mpr
  intro x _
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ rfl
  simp

private theorem one_mem_reps (hc : neutral H = H) (hf : Finite (Subgroup.center H))
    {R} (hR : EllReps H H R) : (1 : ComplexGL n) ∈ R := by
  have he : Elliptic H 1 := by
    constructor
    · change Module.End.IsSemisimple (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ))
      rw [Matrix.toLin'_one]
      exact Module.End.isSemisimple_id
    · rwa [cent_one_eq hc, hc]
  obtain ⟨r, ⟨hr, g, _, hgr⟩, _⟩ := hR.2 1 H.one_mem he
  simpa [← hgr] using hr

private theorem strict_weight (hc : neutral H = H) {R : Finset (ComplexGL n)}
    (hR : 1 ∈ R) (σ τ : Sigma) (hlt : σ H < τ H)
    (he : ∀ s, cent H s ≠ H → σ (neutral (cent H s)) = τ (neutral (cent H s))) :
    eWeight σ H R < eWeight τ H R := by
  apply Finset.sum_lt_sum
  · intro s _
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    by_cases hs : cent H s = H
    · rw [hs, hc]
      exact hlt.le
    · exact (he s hs).le
  · refine ⟨1, hR, ?_⟩
    have hindex : componentOrder (cent H 1) = 1 :=
      connected_order (by rw [cent_one_eq hc, hc])
    simpa [hindex, cent_one_eq hc, hc] using hlt

/-- The elliptic sums on one common transversal per group determine a supported family. -/
theorem sigmaUniqueness : SigmaUniquenessStatement := by
  intro σ τ hσ hτ he
  funext n H
  -- Induct over all subgroups, so no reductivity proof is needed at a smaller span.
  induction h : Module.finrank ℂ (matrixSpan H) using Nat.strong_induction_on generalizing H with
  | h k ih =>
    by_contra hne
    have hd : Reductive H ∧ neutral H = H ∧ Finite (Subgroup.center H) := by
      by_cases hs : σ H = 0
      · exact hτ H (fun ht => hne (hs.trans ht.symm))
      · exact hσ H hs
    obtain ⟨hred, hc, hf⟩ := hd
    obtain ⟨R, hR, heq⟩ := he H hred hc hf
    have h1 := one_mem_reps hc hf hR
    have agree (s) (hs : cent H s ≠ H) :
        σ (neutral (cent H s)) = τ (neutral (cent H s)) := by
      apply ih _ _ _ rfl
      rw [← h]
      exact Submodule.finrank_lt_finrank_of_lt (span_lt_of_cent_ne hc s hs)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (strict_weight hc h1 σ τ hlt agree).ne heq
    · exact (strict_weight hc h1 τ σ hgt (fun s hs => (agree s hs).symm)).ne heq.symm

end Langlands.Stabilization.StandardModel
