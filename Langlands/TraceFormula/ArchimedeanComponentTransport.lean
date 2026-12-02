import Langlands.TraceFormula.ArchimedeanUnitaryCharacterSeparationStatement
import Langlands.Representation.Unitary.IntegratedOperator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Transport of archimedean components to `GL_n(F ⊗ ℝ)`

Let `G` be a topological group with an isomorphism of topological groups
`e : G ≃ₜ* GL_n(F ⊗ ℝ)`, where `GL_n(F ⊗ ℝ) = InfiniteAdelicGL F n` for a number field `F`. A
norm-preserving, continuous and topologically irreducible representation `σ` of `G` on a Hilbert
space becomes, through `e`, an irreducible unitary representation `transport e σ` of
`GL_n(F ⊗ ℝ)`; the integrated operator of `σ` at `f ∘ e` is the integrated operator of
`transport e σ` at the test function `f` for the image measure; and unitary equivalence of
transported representations is unitary equivalence of the original ones. See the paired
Markdown.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.ArchimedeanGL

universe uG uH uH'

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {G : Type uG} [Group G] [TopologicalSpace G]
  (e : G ≃ₜ* InfiniteAdelicGL F n)
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type uH'} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The representation `g ↦ σ (e⁻¹ g)` of `GL_n(F ⊗ ℝ)`. -/
def transport (σ : G →* (H →L[ℂ] H)) : InfiniteAdelicGL F n →* (H →L[ℂ] H) :=
  σ.comp e.symm.toMonoidHom

omit [NumberField F] in
@[simp] theorem transport_apply (σ : G →* (H →L[ℂ] H)) (g : InfiniteAdelicGL F n) :
    transport e σ g = σ (e.symm g) := rfl

omit [NumberField F] in
/-- A continuous, norm-preserving, topologically irreducible representation transports to an
irreducible unitary representation of `GL_n(F ⊗ ℝ)`. -/
theorem isIrreducibleUnitaryRepresentation_transport (σ : G →* (H →L[ℂ] H))
    (hc : Langlands.Archimedean.IsContinuousRepresentation σ)
    (hn : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hi : Langlands.Archimedean.IsTopologicallyIrreducible σ) :
    IsIrreducibleUnitaryRepresentation (transport e σ) := by
  refine ⟨⟨?_, fun g x y => ?_⟩, hi.1, fun W hW hinv => hi.2 W hW fun g w hw => ?_⟩
  · have h : Continuous fun p : InfiniteAdelicGL F n × H => (e.symm p.1, p.2) :=
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
    exact hc.comp h
  · exact (LinearMap.norm_map_iff_inner_map_map (σ (e.symm g)).toLinearMap).mp
      (hn (e.symm g)) x y
  · have h := hinv (e g) w hw
    rwa [transport_apply, e.symm_apply_apply] at h

variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]

omit [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)] in
/-- A smooth compactly supported test function on `GL_n(F ⊗ ℝ)` pulled back along `e` is
integrable for every measure that is finite on compact sets. -/
theorem integrable_smoothCompactKernel_comp (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : SmoothCompactKernel F n) : Integrable (fun x => f.val.val (e x)) μ := by
  have hcont : Continuous (fun x => f.val.val (e x)) :=
    (kernelToContinuousMap F n f).continuous.comp e.continuous
  have hsupp : HasCompactSupport (fun x => f.val.val (e x)) :=
    (smoothCompactKernel_hasCompactSupport F n f).comp_homeomorph e.toHomeomorph
  exact hcont.integrable_of_hasCompactSupport hsupp

variable [CompleteSpace H]

/-- The integrated operator of `σ` at `f ∘ e` is the integrated operator of the transported
representation at `f`, for the image measure. -/
theorem isIntegratedOperator_transport (μ : Measure G) (σ : G →* (H →L[ℂ] H))
    (hn : ∀ g x, ‖σ g x‖ = ‖x‖) (hm : ∀ x : H, AEStronglyMeasurable (fun g => σ g x) μ)
    (f : SmoothCompactKernel F n) (hf : Integrable (fun x => f.val.val (e x)) μ) :
    IsIntegratedOperator (μ.map e) (transport e σ) f
      (Langlands.Analysis.integratedIsometricAction μ σ hn hm (fun x => f.val.val (e x)) hf) := by
  intro x
  rw [Langlands.Analysis.integratedIsometricAction_apply]
  have h := (MeasureTheory.integral_map_equiv (μ := μ) e.toHomeomorph.toMeasurableEquiv
    (fun g => f.val.val g • transport e σ g x)).symm
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f.val.val (e g) • σ g x = f.val.val (e g) • σ (e.symm (e g)) x
  rw [e.symm_apply_apply]

omit [NumberField F] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (InfiniteAdelicGL F n)]
  [BorelSpace (InfiniteAdelicGL F n)] [CompleteSpace H] in
/-- Transported representations are unitarily equivalent if and only if the original ones are
intertwined by a surjective linear isometry. -/
theorem unitarilyEquivalent_transport_iff (σ : G →* (H →L[ℂ] H)) (τ : G →* (H' →L[ℂ] H')) :
    UnitarilyEquivalent (transport e σ) (transport e τ) ↔
      ∃ E : H ≃ₗᵢ[ℂ] H', ∀ g x, E (σ g x) = τ g (E x) := by
  constructor
  · rintro ⟨E, hE⟩
    refine ⟨E, fun g x => ?_⟩
    have h := hE (e g) x
    rwa [transport_apply, transport_apply, e.symm_apply_apply] at h
  · rintro ⟨E, hE⟩
    exact ⟨E, fun g x => hE (e.symm g) x⟩

end Langlands.TraceFormula.ArchimedeanUnitary
