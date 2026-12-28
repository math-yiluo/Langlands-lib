import Langlands.Stabilization.StandardModel.SigmaStatement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Recursion for the connected elliptic expansion -/

namespace Langlands.Stabilization.StandardModel.SigmaRecursion

open Endoscopy.Parameter Coefficient
open scoped Classical
noncomputable section

variable {n : ℕ} {H : Subgroup (ComplexGL n)}

def matrixSpan (A : Subgroup (ComplexGL n)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  Submodule.span ℂ (Units.val '' (A : Set (ComplexGL n)))

theorem neutral_le_self (A : Subgroup (ComplexGL n)) : neutral A ≤ A := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

theorem span_lt_of_cent_ne (hc : neutral H = H) (s : ComplexGL n)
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

theorem one_mem_reps (hc : neutral H = H) (hf : Finite (Subgroup.center H))
    {R} (hR : EllReps H H R) : (1 : ComplexGL n) ∈ R := by
  have he : Elliptic H 1 := by
    constructor
    · change Module.End.IsSemisimple (Matrix.toLin' (1 : Matrix (Fin n) (Fin n) ℂ))
      rw [Matrix.toLin'_one]
      exact Module.End.isSemisimple_id
    · rwa [cent_one_eq hc, hc]
  obtain ⟨r, ⟨hr, g, _, hgr⟩, _⟩ := hR.2 1 H.one_mem he
  simpa [← hgr] using hr

/-- Groups on which the constants can be nonzero. -/
def Eligible (G : Subgroup (ComplexGL n)) : Prop :=
  Reductive G ∧ neutral G = G ∧ Finite (Subgroup.center G)

/-- Choose one system of representatives of each kind at every eligible group. -/
structure Choices where
  weyl : ∀ {m : ℕ} (G : Subgroup (ComplexGL m)), Eligible G → WeylFibre G G
  reps : ∀ {m : ℕ} (G : Subgroup (ComplexGL m)), Eligible G → Finset (ComplexGL m)
  elliptic : ∀ {m : ℕ} (G : Subgroup (ComplexGL m)) (h : Eligible G),
    EllReps G G (reps G h)

theorem full_union (G : Subgroup (ComplexGL n)) : ComponentUnion G G := by
  refine ⟨Set.Subset.rfl, ?_⟩
  intro x hx y hy
  simpa using G.mul_mem (neutral_le_self G hy) hx

def choices (h : SigmaEnumerations) : Choices where
  weyl G hG := Classical.choice (h G hG.1 _ (full_union G)).1
  reps G hG := Classical.choose (h G hG.1 _ (full_union G)).2
  elliptic G hG := Classical.choose_spec (h G hG.1 _ (full_union G)).2

/-- Number of terms in the elliptic sum with the full centralizer. -/
def diagonal (G : Subgroup (ComplexGL n)) (R : Finset (ComplexGL n)) : ℝ :=
  ∑ s ∈ R, if cent G s = G then (1 : ℝ) else 0

private theorem diagonal_pos (h : Eligible H) {R} (hR : EllReps H H R) : 0 < diagonal H R := by
  apply Finset.sum_pos'
  · intro s _
    split <;> simp
  · exact ⟨1, one_mem_reps h.2.1 h.2.2 hR, by simp [cent_one_eq h.2.1]⟩

/-- Sum of the terms with proper centralizer. -/
def offDiagonal (σ : Sigma) (G : Subgroup (ComplexGL n)) (R : Finset (ComplexGL n)) : ℝ :=
  ∑ s ∈ R, if cent G s = G then 0 else
    (componentOrder (cent G s) : ℝ)⁻¹ * σ (neutral (cent G s))

theorem decompose (σ : Sigma) (hc : neutral H = H) (R : Finset (ComplexGL n)) :
    eWeight σ H R = diagonal H R * σ H + offDiagonal σ H R := by
  unfold diagonal offDiagonal eWeight
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : cent H s = H
  · have heq : neutral (cent H s) = cent H s := by rw [he, hc]
    rw [connected_order heq]
    simp [he, hc]
  · simp [he]

/-- Solve for the diagonal term using the lower-dimensional values. -/
def value (C : Choices) {m : ℕ} (G : Subgroup (ComplexGL m)) : ℝ :=
  if h : Eligible G then
    (iWeight (C.weyl G h) - ∑ s ∈ C.reps G h,
      if hs : cent G s = G then 0 else
        (componentOrder (cent G s) : ℝ)⁻¹ * value C (neutral (cent G s))) /
      diagonal G (C.reps G h)
  else 0
termination_by Module.finrank ℂ (matrixSpan G)
decreasing_by
  exact Submodule.finrank_lt_finrank_of_lt (span_lt_of_cent_ne h.2.1 s hs)

theorem supported (C : Choices) : SigmaSupport (value C) := by
  intro m G hn
  by_contra h
  change ¬ Eligible G at h
  change value C G ≠ 0 at hn
  rw [value, dite_eq_right h] at hn
  exact hn rfl

/-- At every eligible connected group the chosen two enumerations agree. -/
theorem comparison (C : Choices) (h : Eligible H) :
    iWeight (C.weyl H h) = eWeight (value C) H (C.reps H h) := by
  rw [decompose _ h.2.1]
  have he : value C H = (iWeight (C.weyl H h) - offDiagonal (value C) H (C.reps H h)) /
      diagonal H (C.reps H h) := by
    rw [value, dite_eq_left h]
    simp only [offDiagonal, dite_eq_ite]
  rw [he, mul_div_cancel₀ _ (diagonal_pos h (C.elliptic H h)).ne', sub_add_cancel]

/-- The recurrence is forced by the single-component identity. -/
theorem forced (u : SigmaUniquenessStatement) (C : Choices) (σ : Sigma)
    (hs : SigmaSupport σ) (h : SigmaComponent σ) : @σ = @value C := by
  apply u σ (value C) hs (supported C)
  intro m G hr hc hf
  have hG : Eligible G := ⟨hr,hc,hf⟩
  refine ⟨C.reps G hG, C.elliptic G hG, ?_⟩
  have he : Component G 1 = (G : Set _) := by
    ext x
    simp [Component, hc]
  have h' := h G hr 1 G.one_mem
  rw [he] at h'
  exact (h' (C.weyl G hG) _ (C.elliptic G hG)).symm.trans (comparison C hG)

/-- Once enumeration and central quotients are available, it suffices to check
the remaining laws on one recursively constructed family. -/
theorem sigma_of_laws (u : SigmaUniquenessStatement) (e : SigmaEnumerations)
    (q : CentralQuotientRealizations) (C : Choices)
    (hq : SigmaQuotient (value C)) (hc : SigmaComponent (value C))
    (hu : SigmaUnion (value C)) : SigmaStatement := by
  refine ⟨e, q, value C, ⟨supported C, hq, hc, hu⟩, ?_⟩
  exact fun σ hs => forced u C σ hs.1 hs.2.2.1

end
end Langlands.Stabilization.StandardModel.SigmaRecursion
