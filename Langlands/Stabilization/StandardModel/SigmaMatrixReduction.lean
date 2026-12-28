import Langlands.Stabilization.StandardModel.TorusRank

/-! Reduction after construction of the Weyl fibres. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SigmaMatrixReduction

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction SigmaReductions

def ConnectedReps : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Eligible H → ∃ R, EllReps H H R

def system (h : ConnectedReps) : Choices where
  weyl _ hr := Classical.choice (MaximalTorus.exists_weyl hr.1)
  reps H hr := Classical.choose (h H hr)
  elliptic H hr := Classical.choose_spec (h H hr)

theorem enumeration (ht : TorusConjugacy) (C : Choices)
    (hd : SigmaConnected.Disconnected (value C)) : EnumerationInput := by
  intro m H hr
  refine ⟨MaximalTorus.exists_weyl hr,?_⟩
  intro hn g hg
  by_cases hc : neutral H = H
  · have heq : Component H g = (H : Set _) := by
      ext x
      change x * g⁻¹ ∈ neutral H ↔ x ∈ H
      rw [hc]
      exact ⟨fun hx => by simpa using H.mul_mem hx hg, fun hx => H.mul_mem hx (H.inv_mem hg)⟩
    rw [heq]
    by_cases hf : Finite (Subgroup.center H)
    · exact ⟨_,C.elliptic H ⟨hr,hc,hf⟩⟩
    have : Infinite (Subgroup.center H) := ⟨hf⟩
    refine ⟨∅,by simp,fun x hx hel => False.elim ?_⟩
    exact InfiniteCenter.not_elliptic ht (fun _ h => MaximalTorus.exists_weyl h) hr hc hx hel
  obtain ⟨_,R,hR,_⟩ := hd H hr hc hn g hg
  exact ⟨R,hR⟩

theorem reduce (ht : TorusConjugacy) (h : ConnectedReps) (t : TorusComparisonStatement)
    (r : CentralQuotientRealizations) (hd : SigmaConnected.Disconnected (value (system h))) :
    SigmaStatement :=
  CentralizerReductive.reduce ht (enumeration ht (system h) hd) t r (system h) hd

end Langlands.Stabilization.StandardModel.SigmaMatrixReduction
