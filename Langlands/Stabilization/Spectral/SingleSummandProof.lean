import Langlands.Stabilization.Spectral.SingleSummand
import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof

/-! # Multiplicity one and restriction of the selected operator to fixed vectors -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.L2Factorization

namespace Langlands.Stabilization.Spectral

open SelectedTrace

section Hilbert

variable {A H : Type*} [Group A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : Representation ℂ A H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- If the multiplicity space is a line, the inclusion spans the intertwiners. -/
theorem isotypicPart_eq_of_multiplicity_one (P : PointedIrreducible ρ)
    (hm : Module.finrank ℂ (multiplicity hρ P) = 1) :
    isotypicPart ρ hρ P.space = P.space := by
  let I := intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
  let j : I := ⟨P.space.subtypeL, mem_intertwiners.mpr ⟨fun _ => Submodule.mem_top,
    fun _ _ => rfl⟩⟩
  have hj : j ≠ 0 := by
    intro hz
    have hp : (P.point : H) = 0 := congrArg (fun f : I => f.val P.point) hz
    have hn := P.norm_point
    rw [show P.point = 0 from Subtype.ext hp, norm_zero] at hn
    exact zero_ne_one hn
  have hi : Module.finrank ℂ I = 1 := by
    let e : multiplicity hρ P ≃ₗᵢ[ℂ] I := L2Factorization.lift (boundedAction ρ hρ) ⊤
      P.space (P.invariant hρ) (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point
    exact e.toLinearEquiv.finrank_eq.symm.trans hm
  refine le_antisymm ?_ (le_isotypicPart hρ P.irreducible)
  rw [← topologicalClosure_span_values_eq_isotypicPart]
  refine Submodule.topologicalClosure_minimal _ ?_ P.irreducible.1
  rw [Submodule.span_le]
  rintro _ ⟨T, hT, x, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp hi ⟨T, hT⟩
  have he : c • (x : H) = T x := congrArg (fun f : I => f.val x) hc
  rw [← he]
  exact P.space.smul_mem c x.property

private theorem trace_congr {D E : Submodule ℂ H} [CompleteSpace D] [CompleteSpace E]
    (K : Subgroup A) (T : H →L[ℂ] H) (h : D = E) :
    fixedTrace ρ hρ D K T = fixedTrace ρ hρ E K T := by
  subst E
  rfl

private theorem only_part {S : Set (isotypicParts ρ hρ)} (P : PointedIrreducible ρ)
    (hs : S = {⟨isotypicPart ρ hρ P.space, P.space, P.irreducible, rfl⟩})
    (hm : Module.finrank ℂ (multiplicity hρ P) = 1) :
    ∃ e : S, e.val.val = P.space ∧ (∀ b : S, b = e) ∧ space S = P.space := by
  let e : S := ⟨⟨isotypicPart ρ hρ P.space, P.space, P.irreducible, rfl⟩,
    by rw [hs]; exact Set.mem_singleton _⟩
  have he : e.val.val = P.space := isotypicPart_eq_of_multiplicity_one hρ P hm
  have hu (b : S) : b = e := by
    exact Subtype.ext (Set.mem_singleton_iff.mp (hs.le b.property))
  refine ⟨e, he, hu, le_antisymm ?_ ?_⟩
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun b => ?_) P.irreducible.1
    rw [hu b, he]
  · rw [← he]
    exact (le_iSup (fun b : S => b.val.val) e).trans (Submodule.le_topologicalClosure _)

end Hilbert

/-- The single selected isotypic class contributes the trace on the fixed vectors of
its unique copy. -/
theorem singleSummand : SingleSummandStatement := by
  intro F _ _ G _ _ hG d hsmooth ν L V c P ρ hρ S K hs hm
  obtain ⟨e, he, hu, hspace⟩ := only_part hρ P hs hm
  refine ⟨hspace, ?_⟩
  intro finf fs hf U hU T
  have hK := CanonicalSelectedTrace.leftInvariant L V finf fs
  have hfix : twistImage U e.val.val = e.val.val := by rw [he, hU]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have h := CanonicalSelectedTrace.maps_fixed hG U S K e hfix _ hf hK x (he.symm ▸ hx)
    rw [he] at h
    exact h
  · let i : {b : S // twistImage U b.val.val = b.val.val} := ⟨e, hfix⟩
    unfold CanonicalSelectedTrace.term
    rw [tsum_eq_single i (fun j hj => (hj (Subtype.ext (hu j.val))).elim)]
    exact trace_congr hρ K T he
  · intro hest
    obtain ⟨htr, heq⟩ := CanonicalSelectedTrace.trace_eq hG U S K _ hf hK hest
    exact ⟨htr, heq.symm.trans (trace_congr hρ K T hspace)⟩

end Langlands.Stabilization.Spectral
