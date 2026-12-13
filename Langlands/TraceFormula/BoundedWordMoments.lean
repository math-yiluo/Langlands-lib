import Langlands.TraceFormula.BoundedCharacterSeparationProof
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Separation by products of bounded scalar coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

variable {ι W : Type*}

/-- A signed comparison tested at words in bounded coordinates closed under
conjugation. Coordinates in a word may repeat, including at the same place. -/
def BoundedWordMoments (z : ι → W → ℂ) (c : ι → ℂ) : Prop :=
  (∀ w, ∃ B : ℝ, ∀ i, ‖z i w‖ ≤ B) ∧
  (∀ w, ∃ v, ∀ i, z i v = starRingEnd ℂ (z i w)) ∧
  ∀ l : List W, HasSum (fun i => c i * (l.map (z i)).prod) 0

namespace BoundedWordMoments

variable {z : ι → W → ℂ} {c : ι → ℂ}

theorem hasSum (h : BoundedWordMoments z c) : HasSum c 0 := by
  simpa using h.2.2 []

private theorem mul (h : BoundedWordMoments z c) {f : ι → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ (Set.range fun w i => z i w)) :
    BoundedWordMoments z (fun i => c i * f i) := by
  induction hf using Algebra.adjoin_induction generalizing c with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨h.1, h.2.1, fun l => by simpa [mul_assoc] using h.2.2 (w :: l)⟩
  | algebraMap a =>
    refine ⟨h.1, h.2.1, fun l => ?_⟩
    simpa [mul_right_comm _ a, mul_assoc, mul_comm a] using (h.2.2 l).mul_right a
  | add x y _ _ hx hy =>
    refine ⟨h.1, h.2.1, fun l => ?_⟩
    simpa [mul_add, add_mul] using ((hx h).2.2 l).add ((hy h).2.2 l)
  | mul x y _ _ hx hy =>
    simpa only [Pi.mul_apply, mul_assoc] using hy (hx h)

/-- The signed mass on any joint fibre is zero. -/
theorem fibre (h : BoundedWordMoments z c) (a : W → ℂ) :
    HasSum (fun i : {i // z i = a} => c i.val) 0 := by
  classical
  by_cases ha : ∃ i, z i = a
  · obtain ⟨j, rfl⟩ := ha
    let A := Algebra.adjoin ℂ (Set.range fun w i => z i w)
    let χ (i : ι) (_ : Unit) : A →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) i).comp A.val
    have hb (f : ι → ℂ) (hf : f ∈ A) : ∃ B : ℝ, ∀ i, ‖f i‖ ≤ B := by
      unfold A at hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨w, rfl⟩ := hx
        exact h.1 w
      | algebraMap r => exact ⟨‖r‖, fun _ => le_rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨B, hB⟩ := hx
        obtain ⟨C, hC⟩ := hy
        exact ⟨B + C, fun i => (norm_add_le _ _).trans (add_le_add (hB i) (hC i))⟩
      | mul x y _ _ hx hy =>
        obtain ⟨B, hB⟩ := hx
        obtain ⟨C, hC⟩ := hy
        refine ⟨B * C, fun i => ?_⟩
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul (hB i) (hC i) (norm_nonneg _) ((norm_nonneg _).trans (hB i))
    have hc (f : ι → ℂ) (hf : f ∈ A) : star f ∈ A := by
      unfold A at hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨w, rfl⟩ := hx
        obtain ⟨v, hv⟩ := h.2.1 w
        exact Algebra.subset_adjoin ⟨v, funext hv⟩
      | algebraMap r => exact A.algebraMap_mem (star r)
      | add x y _ _ hx hy => rw [star_add]; exact A.add_mem hx hy
      | mul x y _ _ hx hy => rw [star_mul]; exact A.mul_mem hy hx
    have he (i : ι) : z i = z j ↔ ∀ u, χ i u = χ j u := by
      constructor
      · intro hij u
        have hs (f : ι → ℂ) (hf : f ∈ A) : f i = f j := by
          unfold A at hf
          induction hf using Algebra.adjoin_induction with
          | mem x hx =>
            obtain ⟨w, rfl⟩ := hx
            exact congrFun hij w
          | algebraMap r => rfl
          | add x y _ _ hx hy => exact congrArg₂ (· + ·) hx hy
          | mul x y _ _ hx hy => exact congrArg₂ (· * ·) hx hy
        exact AlgHom.ext fun f => hs f.val f.property
      · intro hij
        exact funext fun w => DFunLike.congr_fun (hij ())
          (⟨fun i => z i w, Algebra.subset_adjoin ⟨w, rfl⟩⟩ : A)
    let e := Equiv.subtypeEquivRight he
    apply (e.hasSum_iff (f := fun i => c i.val)).mpr
    apply boundedCharacterSeparation ι Unit (fun _ => A) χ c h.hasSum.summable
      (fun _ f => hb f.val f.property)
      (fun _ f => ⟨⟨star f.val, hc f.val f.property⟩, fun _ => rfl⟩)
    intro T f
    have hh := (h.mul (f := ∏ u ∈ T, (f u).val) (A.prod_mem fun u _ => (f u).property)).hasSum
    simp only [Finset.prod_apply] at hh
    exact hh
  · let : IsEmpty {i // z i = a} := ⟨fun i => ha ⟨i.val, i.property⟩⟩
    exact hasSum_empty

end BoundedWordMoments

end Langlands.TraceFormula
