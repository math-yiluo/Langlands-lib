import Langlands.TraceFormula.Ordinary.ChamberRay
import Langlands.TraceFormula.Ordinary.OutsideOrientation
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof

/-! # First-order scalar corrections before chamber estimates -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Langlands.GMFamily Filter
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting OutsideRatios WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a U : Submodule ℝ E}

/-- Root factors that agree with the constant one to first order at zero. -/
structure RootJet (R : Finset E) where
  roots : Finset E
  subset : roots ⊆ R
  factor : E → ℝ → ℂ
  jet : ∀ α ∈ roots, factor α 0 = 1 ∧ HasDerivAt (factor α) 0 0

namespace RootJet

def half {s : Finset E} (hs : s ⊆ R) (f : E → ℝ → ℂ)
    (hf : ∀ α ∈ s, f α 0 ≠ 0 ∧ DifferentiableAt ℝ (f α) 0) : RootJet R :=
  ⟨s, hs, fun α => halfCorrection (f α),
    fun α hα => (correction_jets (hf α hα).1 (hf α hα).2).1⟩

variable (J : RootJet R)

def act (c : Family a) : Family a := correct a J.roots J.factor c

/-- Fine roots lost in passing to a coarser chamber restrict to zero there. -/
theorem induced_act (hR : IsRootSet R) (hle : U ≤ a) (c : Family a)
    {Q : Finset E} (hQ : Q ∈ parabolics R U) (Λ : StrongDual ℝ U) :
    J.act (inducedFamily R U a c) Q Λ = inducedFamily R U a (J.act c) Q Λ := by
  have h : ∃ P ∈ parabolics R a, Q ⊆ P := exists_fine_parabolic_extension hle hQ
  simp only [act, correct, inducedFamily, dite_eq_left h]
  apply congrArg (· * c h.choose (extendParam U a Λ))
  refine Finset.prod_congr rfl fun α hα => ?_
  have he : extendParam U a Λ (restrictedRoot a α) = Λ (restrictedRoot U α) := by
    change Λ (restrictedRoot U (restrictedRoot a α : E)) = _
    rw [restrictedRoot_nested hle]
  rw [he]
  by_cases hq : α ∈ Q
  · simp [hq, h.choose_spec.2 hq]
  by_cases hp : α ∈ h.choose
  · have hz : restrictedRoot U α = 0 := by
      by_contra hn
      have hm := (Chamber.neg_mem_iff hR hQ (J.subset hα) hn).mpr hq
      exact Chamber.neg_not_mem h.choose_spec.1 hp (h.choose_spec.2 hm)
    simp [hq, hp, hz, (J.jet α hα).1]
  simp [hq, hp]

theorem limit (hR : IsRootSet R) (ha : IsLeviSpace R a) {c : Family a}
    (hc : IsFamily R a c) (hU : U ∈ leviSpaces R a) :
    Tendsto (fun y : U => cM R U (inducedFamily R U a (J.act c)) (innerSL ℝ y))
      (approach R U) (𝓝 (inducedValue R a c U)) := by
  obtain ⟨hle, hu⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  have hg : IsFamilyGerm R U (inducedFamily R U a c) :=
    ⟨_, isFamily_inducedFamily hR hle hc, Eventually.of_forall fun _ _ _ => rfl⟩
  have ht : Tendsto (fun y : U => innerSL ℝ y) (approach R U)
      (𝓝[{Λ : StrongDual ℝ U | ∀ Q ∈ parabolics R U, theta U Q Λ ≠ 0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨inner_approach R U, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy Q hQ
    exact theta_ne_zero_of_offWalls hR hu (Finset.Subset.refl R) hQ hy
  obtain ⟨z, hz, _⟩ := hg.existsUnique_weight hR hu
  have he : inducedValue R a c U = z :=
    tendsto_nhds_unique (induced_limit hR ha hc hU) (hz.comp ht)
  rw [he]
  have hw := hz.correct_of_deriv_zero hR hu hg J.subset J.factor J.jet
  have hw' : HasWeight R U (inducedFamily R U a (J.act c)) z :=
    hw.congr (Eventually.of_forall fun Λ _ hQ => J.induced_act hR hle c hQ Λ)
  exact hw'.comp ht

end RootJet

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}

/-- Control is needed only after correction. The correcting factors need no
uniform bounds in the twist variable. -/
theorem ChamberRay.controlled_corrected (r : ChamberRay R U) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a) {c : X → Family a}
    (hf : ∀ x, IsFamily R a (c x)) (J : X → RootJet R)
    (hc : ∀ Q ∈ parabolics R a, Nonempty (RayControl p
      (fun x t => (J x).act (c x) Q (extendParam U a (t • r.dir))))) :
    ControlledScalar p (fun x => inducedValue R a (c x) U) := by
  refine r.controlled hR ((mem_leviSpaces_iff hR ha U).mp hU).2
    (fun x => (J x).limit hR ha (hf x) hU) ?_
  intro Q _
  by_cases h : ∃ Q' ∈ parabolics R a, Q ⊆ Q'
  · simp only [inducedFamily, dite_eq_left h]
    exact hc h.choose h.choose_spec.1
  · simp only [inducedFamily, dite_eq_right h]
    exact ⟨RayControl.const p 0⟩

end Langlands.TraceFormula.Ordinary.ChamberSplitting
