import Langlands.TraceFormula.TwistedDiscrete.TraceStatement
import Langlands.TraceFormula.TwistedDiscrete.TransportStatement
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof
import Langlands.TraceFormula.TwistedDiscrete.NonfixedVanishing
import Langlands.Analysis.CompressionSubspace

/-! # The twisted trace on the discrete part as a sum over fixed classes: proof

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
pp. 1203–1206. This module reduces `DiscreteTwistedTraceStatement` to two facts on the isotypic
parts: distinct isotypic parts are orthogonal and span a dense subspace of the discrete part
(`IsotypicDecompositionStatement`), and the compression of `X U` to an isotypic part moved by the
twist vanishes (`NonfixedVanishingStatement`).

* `isHilbertSum_comap_of_closure_iSup`: pairwise orthogonal complete subspaces `F i` of a Hilbert
  space form, viewed inside the closure `D` of their sum, a Hilbert sum of `D`.
* `hasSum_trace_summandCompression_of_closure_iSup`: for such a family and a bounded `B` whose
  compression to `D` is trace class, the compressions of `B` to the `F i` are trace class and
  their traces sum to the trace of the compression to `D`.
* `hasSum_trace_fixedIsotypicParts`: for an injectively indexed family of isotypic parts with
  closed span `D`, the trace of `(X U)_D` is the sum over the members fixed by the twist.
* `discreteTwistedTrace_of_isotypicDecomposition_of_nonfixedVanishing`: the reduction.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uG uH uι

section HilbertSum

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Pairwise orthogonal subspaces `F i`, viewed inside the closure `D` of their sum, form a
Hilbert sum of `D`. -/
theorem isHilbertSum_comap_of_closure_iSup {ι : Type uι} (D : Submodule ℂ H) [CompleteSpace D]
    (F : ι → Submodule ℂ H) [∀ i, CompleteSpace (Submodule.comap D.subtype (F i))]
    (hF : Pairwise fun i j => (F i).IsOrtho (F j))
    (hD : (⨆ i, F i).topologicalClosure = D) :
    IsHilbertSum ℂ (fun i => Submodule.comap D.subtype (F i))
      (fun i => (Submodule.comap D.subtype (F i)).subtypeₗᵢ) := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr fun i j hij => ?_) ?_
  · exact fun _ hx _ hy => hF hij hx _ hy
  · have hle : ⨆ i, F i ≤ D := hD ▸ Submodule.le_topologicalClosure _
    let Q := (⨆ i, Submodule.comap D.subtype (F i)).topologicalClosure
    have hDc : IsClosed (D : Set H) := hD ▸ Submodule.isClosed_topologicalClosure _
    have hc : IsClosed (Q.map D.subtype : Set H) := by
      rw [Submodule.map_coe]
      exact hDc.isClosedEmbedding_subtypeVal.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
    have he : D ≤ Q.map D.subtype := by
      conv_lhs => rw [← hD]
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun i x hx => ?_) hc
      have hxD : x ∈ D := hle (Submodule.mem_iSup_of_mem i hx)
      exact ⟨⟨x, hxD⟩, Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem (p := fun i => Submodule.comap D.subtype (F i)) i hx), rfl⟩
    intro x _
    obtain ⟨y, hy, heq⟩ := he x.property
    exact (show y = x from Subtype.ext heq) ▸ hy

omit [CompleteSpace H] in
/-- **The trace on the closed span of an orthogonal family.** Let `F i` be pairwise orthogonal
complete subspaces with closed span `D`, and let `B` be a bounded operator whose compression to
`D` is trace class. Then each compression `B_{F i}` is trace class, and the traces of the
`B_{F i}` sum to the trace of `B_D`. -/
theorem hasSum_trace_summandCompression_of_closure_iSup {ι : Type uι} (D : Submodule ℂ H)
    [CompleteSpace D] (F : ι → Submodule ℂ H) [∀ i, CompleteSpace (F i)]
    (hF : Pairwise fun i j => (F i).IsOrtho (F j))
    (hD : (⨆ i, F i).topologicalClosure = D)
    (B : H →L[ℂ] H) (hB : IsTraceClass (summandCompression D B)) :
    (∀ i, IsTraceClass (summandCompression (F i) B)) ∧
      HasSum (fun i => operatorTrace (summandCompression (F i) B))
        (operatorTrace (summandCompression D B)) := by
  have hFD : ∀ i, F i ≤ D := fun i =>
    hD ▸ (le_iSup F i).trans (Submodule.le_topologicalClosure _)
  have : ∀ i, CompleteSpace (Submodule.comap D.subtype (F i)) := fun i =>
    ((completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace (F i))).isClosed.preimage
      D.subtypeL.continuous).completeSpace_coe
  exact hilbertSum_trace_hasSum_comap D F hFD
    (isHilbertSum_comap_of_closure_iSup D F hF hD) B hB

omit [CompleteSpace H] in
/-- The terms of `hasSum_trace_summandCompression_of_closure_iSup` outside a predicate `p` can be
dropped when the corresponding compressions vanish. -/
theorem hasSum_trace_summandCompression_subtype {ι : Type uι} (D : Submodule ℂ H)
    [CompleteSpace D] (F : ι → Submodule ℂ H) [∀ i, CompleteSpace (F i)]
    (hF : Pairwise fun i j => (F i).IsOrtho (F j))
    (hD : (⨆ i, F i).topologicalClosure = D)
    (B : H →L[ℂ] H) (hB : IsTraceClass (summandCompression D B))
    (p : ι → Prop) (hp : ∀ i, ¬ p i → summandCompression (F i) B = 0) :
    HasSum (fun i : {i // p i} => operatorTrace (summandCompression (F i.1) B))
      (operatorTrace (summandCompression D B)) := by
  refine (Function.Injective.hasSum_iff
    (f := fun i => operatorTrace (summandCompression (F i) B))
    Subtype.val_injective fun i hi => ?_).mpr
    (hasSum_trace_summandCompression_of_closure_iSup D F hF hD B hB).2
  have hpi : ¬ p i := fun h => hi ⟨⟨i, h⟩, rfl⟩
  simp only [hp i hpi, operatorTrace_zero]

end HilbertSum

section Twisted

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **The twisted trace on the closed span of isotypic parts.** Let `F` be an injectively indexed
family of isotypic parts with closed span `D`. Assume that distinct isotypic parts are orthogonal
and that the compression of `X U` to an isotypic part moved by the twist is zero. If `(X U)_D` is
trace class, its trace is the sum, over the indices `i` with `U (F i) = F i`, of the traces of
`(X U)_{F i}`. -/
theorem hasSum_trace_fixedIsotypicParts (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (U : H ≃ₗᵢ[ℂ] H) (X : H →L[ℂ] H)
    (hortho : ∀ E E' : isotypicParts ρ hρ, E ≠ E' → (E : Submodule ℂ H).IsOrtho E')
    (hvanish : ∀ E : isotypicParts ρ hρ, twistImage U (E : Submodule ℂ H) ≠ E →
      summandCompression (E : Submodule ℂ H)
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) = 0)
    {ι : Type uι} (F : ι → isotypicParts ρ hρ) (hF : Function.Injective F)
    (D : Submodule ℂ H) [CompleteSpace D]
    (hD : (⨆ i, (F i : Submodule ℂ H)).topologicalClosure = D)
    (hB : IsTraceClass (summandCompression D
      (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))) :
    HasSum (fun i : {i : ι // twistImage U (F i : Submodule ℂ H) = F i} =>
        operatorTrace (summandCompression (F i.1 : Submodule ℂ H)
          (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap)))
      (operatorTrace (summandCompression D
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))) :=
  hasSum_trace_summandCompression_subtype D (fun i => (F i : Submodule ℂ H))
    (fun _ _ hij => hortho _ _ (hF.ne hij)) hD _ hB _ fun i hi => hvanish (F i) hi

/-- **Reduction of `DiscreteTwistedTraceStatement`** to `IsotypicDecompositionStatement` and
`NonfixedVanishingStatement`. -/
theorem discreteTwistedTrace_of_isotypicDecomposition_of_nonfixedVanishing
    (hI : IsotypicDecompositionStatement.{uG, uH}) (hN : NonfixedVanishingStatement.{uG, uH}) :
    DiscreteTwistedTraceStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ θ ω U hU X hX
  obtain ⟨-, hI2, hI3, -⟩ := hI ρ hρ
  have hortho : ∀ E E' : isotypicParts ρ hρ, E ≠ E' → (E : Submodule ℂ H).IsOrtho E' := by
    rintro ⟨E, V, hV, rfl⟩ ⟨E', W, hW, rfl⟩ hne
    exact (hI2 V W hV hW).2 fun h => hne (Subtype.ext h)
  have hvanish : ∀ E : isotypicParts ρ hρ, twistImage U (E : Submodule ℂ H) ≠ E →
      summandCompression (E : Submodule ℂ H)
        (X ∘L U.toContinuousLinearEquiv.toContinuousLinearMap) = 0 := by
    rintro ⟨E, V, hV, rfl⟩ hne
    exact (hN ρ hρ θ ω U hU X hX V hV hne).2
  refine ⟨fun hB => ?_, fun S hB => ?_⟩
  · have hD : (⨆ E : isotypicParts ρ hρ, (E : Submodule ℂ H)).topologicalClosure =
        discretePart ρ := by
      rw [← sSup_eq_iSup']
      exact hI3
    exact hasSum_trace_fixedIsotypicParts ρ hρ U X hortho hvanish (fun E => E)
      (fun _ _ h => h) _ hD hB
  · exact hasSum_trace_fixedIsotypicParts ρ hρ U X hortho hvanish
      (Subtype.val : S → isotypicParts ρ hρ) Subtype.val_injective _ rfl hB

end Twisted

/-- **The twisted trace on the discrete part** and on the closed span of any set of isotypic
parts is the sum of the traces over the isotypic parts fixed by the twist. -/
theorem discreteTwistedTrace : DiscreteTwistedTraceStatement.{uG, uH} :=
  discreteTwistedTrace_of_isotypicDecomposition_of_nonfixedVanishing isotypicDecomposition
    nonfixedVanishing

end Langlands.TraceFormula.TwistedDiscrete
