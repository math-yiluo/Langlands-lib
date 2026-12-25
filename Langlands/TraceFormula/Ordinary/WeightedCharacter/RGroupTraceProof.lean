import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupTrace
import Langlands.Analysis.OperatorTraceProof

/-! # Computing the trace on the R-group multiplicity spaces -/

noncomputable section

open Langlands.FiniteRep.VirtualCharacter Langlands.Analysis.OperatorIdeals
open ContinuousLinearMap

universe u v w x

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

variable {E : Type u} [Group E] {Z : Subgroup E} {χ : Z →* ℂˣ}
  {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sum_trace {ι : Type*} (s : Finset ι) (F : ι → H →L[ℂ] H)
    (h : ∀ i, IsTraceClass (F i)) :
    IsTraceClass (∑ i ∈ s, F i) ∧ operatorTrace (∑ i ∈ s, F i) = ∑ i ∈ s, operatorTrace (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨isTraceClass_zero, operatorTrace_zero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, operatorTrace_add _ _ (h i) ih.1, ih.2]
    exact ⟨isTraceClass_add _ _ (h i) ih.1, rfl⟩

theorem copies_nonempty (a : Label Z χ) : Nonempty (Copies a) := by
  have := isIrreducible_rep a.val
  have : Nontrivial (rep a.val) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ E) (Representation.asModule (rep a.val).ρ)
  exact ⟨⟨0, Module.finrank_pos⟩⟩

theorem sum_dualEntry (a : Label Z χ) (r : E) :
    (∑ i, dualEntry a r i i) = trace a r⁻¹ := by
  rw [trace, character_val, FDRep.character,
    LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ (rep a.val))]
  rfl

namespace Resolution

variable [Fintype E] {P : Type v} {π : Label Z χ → P}
  {V : P → Type x} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  [∀ p, CompleteSpace (V p)] {R : E → H →L[ℂ] H} (d : Resolution π H V R)
  {A : H →L[ℂ] H} {T : ∀ p, V p →L[ℂ] V p}

omit [CompleteSpace H] [∀ p, CompleteSpace (V p)] in
theorem compress (r : E) (a : Label Z χ) (i : Copies a) :
    (d.proj a i).comp ((R r).comp (d.inc a i)) =
      dualEntry a r i i • ContinuousLinearMap.id ℂ _ := by
  rw [d.action, comp_finsetSum, Finset.sum_eq_single i]
  · rw [comp_smul, d.retract, ite_eq_left rfl]
  · intro j _ hji
    rw [comp_smul, d.retract, ite_eq_right (Ne.symm hji), smul_zero]
  · simp

omit [CompleteSpace H] [∀ p, CompleteSpace (V p)] in
theorem expand (hT : ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T (π a))) :
    A = ∑ a, ∑ i, ((d.inc a i).comp (T (π a))).comp (d.proj a i) := by
  conv => lhs; rw [← comp_id A, ← d.total]
  simp only [comp_finsetSum, ← comp_assoc, hT]

theorem traceClass_iff (hT : ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T (π a))) :
    IsTraceClass A ↔ ∀ a, IsTraceClass (T (π a)) := by
  constructor
  · intro hA a
    obtain ⟨i⟩ := copies_nonempty a
    have h := isTraceClass_sandwich A (d.proj a i) (d.inc a i) hA
    rwa [comp_assoc, hT, ← comp_assoc, d.retract, ite_eq_left rfl, id_comp] at h
  · intro h
    rw [d.expand hT]
    exact (sum_trace _ _ fun a => (sum_trace _ _ fun i =>
      isTraceClass_sandwich _ (d.inc a i) (d.proj a i) (h a)).1).1

private theorem trace_copy (r : E) (a : Label Z χ) (i : Copies a) (h : IsTraceClass (T (π a))) :
    operatorTrace ((((R r).comp (d.inc a i)).comp (T (π a))).comp (d.proj a i)) =
      dualEntry a r i i * operatorTrace (T (π a)) := by
  rw [(operatorTraceCyclicity _ _ (T (π a)) ((R r).comp (d.inc a i)) (d.proj a i) h).2.2,
    d.compress, comp_smul, comp_id, operatorTrace_smul _ _ h]

theorem trace_eval (hT : ∀ a i, A.comp (d.inc a i) = (d.inc a i).comp (T (π a)))
    (hA : IsTraceClass A) (r : E) :
    operatorTrace ((R r).comp A) =
      Finsupp.lift ℂ ℂ P (fun p => operatorTrace (T p)) (virtual π r) := by
  have h := (d.traceClass_iff hT).mp hA
  let F (a : Label Z χ) (i : Copies a) :=
    (((R r).comp (d.inc a i)).comp (T (π a))).comp (d.proj a i)
  have hf (a : Label Z χ) (i : Copies a) : IsTraceClass (F a i) :=
    isTraceClass_sandwich _ _ _ (h a)
  have hsum (a : Label Z χ) := sum_trace Finset.univ (F a) (hf a)
  have e : (R r).comp A = ∑ a, ∑ i, F a i := by
    rw [d.expand hT]
    simp only [F, comp_finsetSum, comp_assoc]
  rw [e, (sum_trace _ _ (fun a => (hsum a).1)).2, virtual, map_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [(hsum a).2]
  simp only [F, d.trace_copy r a _ (h a), ← Finset.sum_mul, sum_dualEntry]
  simp [Finsupp.lift_apply]

end Resolution

/-- The Hilbert space operator trace identity of (2.3). -/
theorem trace_expansion : TraceStatement.{u, v, w, x} := by
  intro E _ _ Z χ P π H _ _ _ V _ _ _ R d A T hT
  exact ⟨d.traceClass_iff hT, fun hA r =>
    ⟨isTraceClass_postcomp _ _ hA, d.trace_eval hT hA r⟩⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
