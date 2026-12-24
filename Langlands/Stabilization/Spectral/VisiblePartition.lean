import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof
import Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
import Langlands.Analysis.OperatorTraceProof

/-! # Regrouping compression traces by the isotypic parts visible at a level -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

namespace Langlands.Stabilization.Spectral

variable {G H ι : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Representation ℂ G H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖}

/-- Disjoint blocks of a selection `S` covering all its isotypic parts with
nonzero `K`-fixed vectors. Parts with no such vectors may be omitted. -/
structure VisiblePartition (K : Subgroup G) (S : Set (isotypicParts ρ hρ))
    (A : ι → Set (isotypicParts ρ hρ)) : Prop where
  subset : ∀ i, A i ⊆ S
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  covers : ∀ E : S, fixedIn ρ E.val.val (K : Set G) ≠ ⊥ → ∃ i, E.val ∈ A i

namespace VisiblePartition
variable [CompleteSpace H] {K : Subgroup G} {S : Set (isotypicParts ρ hρ)}
  {A : ι → Set (isotypicParts ρ hρ)}

omit [CompleteSpace H] in
/-- Compressing to a smaller closed subspace preserves trace class. -/
theorem traceClass_of_le {W V : Submodule ℂ H} [CompleteSpace W] [CompleteSpace V]
    (h : W ≤ V) {B : H →L[ℂ] H} (ht : IsTraceClass (summandCompression V B)) :
    IsTraceClass (summandCompression W B) := by
  let : CompleteSpace (W.comap V.subtype) :=
    ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace W)).isClosed.preimage
      V.subtypeL.continuous).completeSpace_coe
  exact (compression_traceClass_of_comap V W h B (isTraceClass_compression _ _ ht)).1

/-- Orthogonal projection onto an invariant subspace preserves the fixed range. -/
theorem fixedTrace_eq_of_range (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (V : Submodule ℂ H)
    [CompleteSpace V] (hi : ∀ g, ∀ x ∈ V, ρ g x ∈ V) {B : H →L[ℂ] H}
    (hr : ∀ k ∈ K, ∀ x, ρ k (B x) = B x) (ht : IsTraceClass (summandCompression V B)) :
    fixedTrace ρ hρ V K B = operatorTrace (summandCompression V B) := by
  let P := fixedIn ρ V (K : Set G)
  let : CompleteSpace P :=
    (isClosed_fixedIn ρ (inner_map_map_of_norm hρ)
      (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace V)).isClosed
      (K : Set G)).completeSpace_coe
  let : CompleteSpace (P.comap V.subtype) :=
    ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace P)).isClosed.preimage
      V.subtypeL.continuous).completeSpace_coe
  have hm (x : V) : summandCompression V B x ∈ P.comap V.subtype := by
    refine ⟨(summandCompression V B x).property, fun k hk => ?_⟩
    change ρ k (V.starProjection (B x)) = V.starProjection (B x)
    rw [← starProjection_map_comm ρ hρ hi, hr k hk]
  have h := compression_trace_of_range (P.comap V.subtype) _ ht hm
  exact (compression_traceClass_of_comap V P (fun _ hx => hx.1) B h.1).2.trans h.2

/-- Orthogonal decomposition followed by compression to the fixed vectors. -/
theorem hasSum_fixed (S : Set (isotypicParts ρ hρ)) {B : H →L[ℂ] H}
    (hr : ∀ k ∈ K, ∀ x, ρ k (B x) = B x) (ht : IsTraceClass (summandCompression (space S) B)) :
    HasSum (fun E : S => fixedTrace ρ hρ E.val.val K B)
      (operatorTrace (summandCompression (space S) B)) := by
  have ho : Pairwise fun E E' : S => E.val.val.IsOrtho E'.val.val := by
    rintro ⟨⟨_, V, hV, rfl⟩, _⟩ ⟨⟨_, W, hW, rfl⟩, _⟩ hn
    exact isotypicPart_isOrtho_of_ne hρ hV hW fun h => hn (Subtype.ext (Subtype.ext h))
  obtain ⟨hc, hs⟩ := hasSum_trace_summandCompression_of_closure_iSup (space S)
    (fun E : S => E.val.val) ho rfl B ht
  exact hs.congr_fun fun E => fixedTrace_eq_of_range hρ _ (invariant_part E.val) hr (hc E)

private theorem zero_of_no_fixed (E : isotypicParts ρ hρ) (B : H →L[ℂ] H)
    (hz : fixedIn ρ E.val (K : Set G) = ⊥) : fixedTrace ρ hρ E.val K B = 0 := by
  let : Subsingleton (fixedIn ρ E.val (K : Set G)) := by rw [hz]; infer_instance
  unfold fixedTrace
  exact (congrArg operatorTrace (Subsingleton.elim _ 0)).trans operatorTrace_zero

theorem traceClass (P : VisiblePartition K S A) {B : H →L[ℂ] H}
    (ht : IsTraceClass (summandCompression (space S) B)) (i : ι) :
    IsTraceClass (summandCompression (space (A i)) B) := by
  apply traceClass_of_le _ ht
  apply Submodule.topologicalClosure_mono
  exact iSup_le fun E => le_iSup (fun E : S => E.val.val) ⟨E.val, P.subset i E.property⟩

/-- All omitted parts have zero fixed trace. The block traces therefore have
unconditional sum equal to the trace on the whole selection. -/
theorem hasSum (P : VisiblePartition K S A) {B : H →L[ℂ] H}
    (hr : ∀ k ∈ K, ∀ x, ρ k (B x) = B x) (ht : IsTraceClass (summandCompression (space S) B)) :
    HasSum (fun i => operatorTrace (summandCompression (space (A i)) B))
      (operatorTrace (summandCompression (space S) B)) := by
  let e : (Σ i, A i) → S := fun p => ⟨p.2.val, P.subset p.1 p.2.property⟩
  have hinj : Function.Injective e := by
    rintro ⟨i, E, hE⟩ ⟨j, F, hF⟩ he
    have hef : E = F := congrArg Subtype.val he
    subst F
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (P.disjoint i j hn) hE hF
    subst j
    rfl
  have hs := hasSum_fixed S hr ht
  have hs' : HasSum (fun p : Σ i, A i => fixedTrace ρ hρ p.2.val.val K B)
      (operatorTrace (summandCompression (space S) B)) := by
    refine (hinj.hasSum_iff (f := fun E : S => fixedTrace ρ hρ E.val.val K B) ?_).mpr hs
    intro E he
    apply zero_of_no_fixed
    by_contra hn
    obtain ⟨i, hi⟩ := P.covers E hn
    exact he ⟨⟨i, E.val, hi⟩, rfl⟩
  exact hs'.sigma fun i => hasSum_fixed (A i) hr (P.traceClass ht i)

end VisiblePartition
end Langlands.Stabilization.Spectral
