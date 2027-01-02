import Langlands.TraceFormula.Ordinary.LevelDistribution
import Langlands.Stabilization.Ordinary.Spectral.TailEstimate

/-! # Passage of the multiplier bound through central selection -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open MeasureTheory Langlands.Stabilization.Ordinary.Spectral.Multiplier
open scoped Classical

namespace Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum

attribute [local instance] affineHom affine finiteType measurable borel prob CentralDatum.invariant

variable {F : Type} [Field F] [NumberField F] {B : GlobalInput F} (P : B.Spectrum)

/-- The radius of a cuspidal datum before projection. -/
def radius (i : P.X) : ℝ := infinitesimalRadius F B.G B.smooth P.C (P.ν i)

/-- A label retained by projection to the prescribed character. -/
def selectedLabel (i : P.X) : Prop := P.terms.χ i = B.A.ζ.comp (CentralFibre.inclusion B.A.Z)

private theorem norm_fibres_le {I : Type*} (q : I → ℝ) (a : I → ℂ) (ha : Summable a)
    (s : Finset ℝ) (c : ℝ)
    (h : ∀ u : Finset I, (∀ i ∈ u, q i ∈ s) → ∑ i ∈ u, ‖a i‖ ≤ c) :
    ∑ t ∈ s, ‖∑' i : q ⁻¹' ({t} : Set ℝ), a i.val‖ ≤ c := by
  let b := {i | q i ∈ s}.indicator (fun i => ‖a i‖)
  have hb : Summable b := ha.norm.indicator _
  have hn (i : I) : 0 ≤ b i := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  have ht : ∑' i, b i ≤ c := by
    apply Real.tsum_le_of_sum_le hn
    intro u
    have hu := h (u.filter fun i => q i ∈ s) (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [Finset.sum_filter] at hu
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hu
    by_cases hi : q i ∈ s <;> simp [b, hi]
  refine le_trans (Finset.sum_le_sum fun t hts => ?_)
    ((hb.hasSum.tsum_fiberwise q).summable.sum_le_tsum s
      (fun t _ => tsum_nonneg fun i => hn i.val) |>.trans ?_)
  · apply (norm_tsum_le_tsum_norm (ha.norm.subtype _)).trans_eq
    refine tsum_congr fun i => ?_
    have hi : q i.val = t := i.property
    simp [b, hi, hts]
  · rwa [(hb.hasSum.tsum_fiberwise q).tsum_eq]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (ρ : W →* V ≃ₗᵢ[ℝ] V) (u : (V → ℂ) → B.A.D.normOne)

/-- Bounds before grouping the cuspidal labels. Only the labels with the
specified central character on the kernel are needed. -/
structure LabelEnvelope (C k r : ℝ) : Prop where
  cost : 0 ≤ C
  growth : 0 < k
  width : 0 ≤ r
  finite : ∀ R : ℝ, ∃ s : Finset ℝ, ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ i, P.selectedLabel i → P.radius i ≤ R → P.terms.J i (u g) ≠ 0 → P.radius i ∈ s
  tail : ∀ R : ℝ, 0 < R → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ∀ U : ℝ, 0 < U → TailBound ρ r R g U → ∀ s : Finset P.X,
      (∀ i ∈ s, P.selectedLabel i ∧ R < P.radius i) →
      ∑ i ∈ s, ‖P.terms.J i (u g)‖ ≤ C * Real.exp (k * N) * U

variable {P ρ u} {C k r : ℝ} (h : P.LabelEnvelope ρ u C k r) {L : B.A.Level}
  {f : (V → ℂ) → L.space}
  (hJ : ∀ a : B.A.D.normOne, HasSum (fun i => P.terms.J i a) (B.T.normOneJ a.val))
  (hf : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → B.A.project (u g) = (L.adelic (f g)).val)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hJ hf in
theorem selected_radius {N : ℝ} (hN : 0 < N) {g : V → ℂ} (hg : BoundedTest ρ N g) (t : ℝ) :
    B.JAt P L t (f g) =
      ∑' i : P.radius ⁻¹' ({t} : Set ℝ), P.terms.selected B.A.ζ i.val (u g) := by
  rw [B.JAt_eq P L hJ t (f g) (u g) (hf N hN g hg)]
  exact P.terms.projectedJAt_eq B.A.ζ B.smooth B.A.central B.dq B.right B.A.continuous
    B.trivial P.C P.ν t (u g) ((hJ _).summable.subtype _)

include h hJ hf in
/-- Central projection and grouping by radius preserve all three constants. -/
theorem LabelEnvelope.project : Envelope ρ (fun t g => B.JAt P L t (f g)) C k r := by
  refine ⟨h.cost, h.growth, h.width, ?_, ?_⟩
  · intro R
    obtain ⟨s, hs⟩ := h.finite R
    refine ⟨s, ?_⟩
    intro N hN g hg t _ ht hne
    by_contra ht'
    apply hne
    rw [selected_radius hJ hf hN hg t]
    refine Eq.trans (tsum_congr (g := fun _ => (0 : ℂ)) ?_) tsum_zero
    intro i
    have hi : P.radius i.val = t := i.property
    by_cases hm : P.selectedLabel i.val
    · have hz : P.terms.J i.val (u g) = 0 := by
        by_contra ne
        exact ht' (hi ▸ hs N hN g hg i.val hm (hi.trans_le ht) ne)
      unfold selectedLabel at hm
      simp [CentralSeries.selected, Set.indicator, hm, hz]
    · unfold selectedLabel at hm
      simp [CentralSeries.selected, Set.indicator, hm]
  · intro R hR N hN g hg U hU hu s hs
    simp only [selected_radius hJ hf hN hg]
    refine norm_fibres_le P.radius _ (P.terms.summable_selected B.A.ζ (u g)
      (hJ _).summable) s _ ?_
    intro a ha
    have he := h.tail R hR N hN g hg U hU hu (a.filter P.selectedLabel) (by
      intro i hi
      obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
      exact ⟨hm, hs _ (ha i hi)⟩)
    rw [Finset.sum_filter] at he
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) he
    by_cases hm : P.selectedLabel i <;> unfold selectedLabel at hm <;>
      simp [selectedLabel, CentralSeries.selected, Set.indicator, hm]

end Langlands.TraceFormula.Ordinary.GlobalInput.Spectrum
