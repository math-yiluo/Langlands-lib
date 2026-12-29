import Langlands.TraceFormula.Local.ConstantTerm.ModulusProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

/-! # Compact support and continuity for the normalized constant term -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- The same compact sets control all pairs of Levi and radical coordinates contributing
through any element of the chosen compact subgroup. -/
theorem LeviChart.compact_bounds {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type v} [TopologicalSpace X]
    {M : Type w} [Group M] [TopologicalSpace M] {Y : Type z} [TopologicalSpace Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
    {S : Set X} (hS : IsCompact S) :
    ∃ (T : Set Y) (U₀ : Set P.U), IsCompact T ∧ IsCompact U₀ ∧
      ∀ y (u : P.U) (k : P.K), B.conj k.val (B.right (P.j y) u.val) ∈ S → y ∈ T ∧ u ∈ U₀ := by
  have hQ := P.product.isProperMap.isCompact_preimage ((P.compact.prod hS).image
    ((ParabolicChart.continuous_conj B P.ambient).comp (continuous_fst.inv.prodMk continuous_snd)))
  refine ⟨_, _, hQ.image continuous_fst, hQ.image continuous_snd, ?_⟩
  intro y u k h
  have hmem : (y, u) ∈ (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ⁻¹'
      ((fun q : G × X => B.conj q.1⁻¹ q.2) '' ((P.K : Set G) ×ˢ S)) :=
    ⟨(k.val, _), ⟨k.property, h⟩, ParabolicChart.conj_inv_conj B k.val _⟩
  exact ⟨⟨(y, u), hmem, rfl⟩, ⟨(y, u), hmem, rfl⟩⟩

/-- For finiteness on compact sets it suffices to treat both branches of the definition
of the Iwasawa measure. A product of two Haar measures has this property, as does zero. -/
theorem IwasawaChart.isFiniteMeasureOnCompacts_radicalMeasure
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    {M : Type w} [Group M] [TopologicalSpace M] [MeasurableSpace M]
    (I : IwasawaChart G M) (dg : Measure G) (dm : Measure M) :
    IsFiniteMeasureOnCompacts (I.radicalMeasure dg dm) := by
  by_cases h : ∃ ν, I.IsProductHaar ν ∧ I.IsIwasawaMeasure dg dm ν
  · obtain ⟨du, hdu, dk, hdk, he⟩ := h.choose_spec.1
    rw [IwasawaChart.radicalMeasure, dite_eq_left h, he]
    infer_instance
  · rw [IwasawaChart.radicalMeasure, dite_eq_right h]
    infer_instance

/-- Every slice of the defining integrand is integrable, and the normalized constant term
is a continuous function with compact support. -/
theorem constantTermCompact : ConstantTermCompactStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P dg _ dm _ ω hω f hf hs
  obtain ⟨y₀⟩ := C.nonempty
  let : LocallyCompactSpace Y :=
    (C.chartHomeomorph P.leviTopological y₀).symm.isClosedEmbedding.locallyCompactSpace
  haveI := P.toIwasawaChart.isFiniteMeasureOnCompacts_radicalMeasure dg dm
  obtain ⟨T, U₀, hT, hU, hb⟩ := P.compact_bounds hs
  have hK : IsCompact (U₀ ×ˢ (Set.univ : Set P.K)) := hU.prod isCompact_univ
  let F := fun y (q : P.U × P.K) =>
    (ω q.2.val : ℂ) * f (B.conj q.2.val (B.right (P.j y) q.1.val))
  have hF : Continuous (Function.uncurry F) := by
    have hχ : Continuous (fun g => (ω g : ℂ)) := Units.continuous_val.comp hω
    exact (hχ.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
      (hf.comp ((ParabolicChart.continuous_conj B P.ambient).comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
          (P.product.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))))
  have hmem : ∀ y q, F y q ≠ 0 → y ∈ T ∧ q.1 ∈ U₀ := fun y q h =>
    hb y q.1 q.2 (subset_tsupport _ (right_ne_zero_of_mul h))
  have hoff : ∀ y q, q ∉ U₀ ×ˢ (Set.univ : Set P.K) → F y q = 0 := by
    intro y q h
    exact by_contra fun h' => h ⟨(hmem y q h').2, Set.mem_univ _⟩
  unfold LeviChart.constantTerm
  refine ⟨fun y => ?_, ?_, HasCompactSupport.intro hT ?_⟩
  · exact (hF.comp (continuous_const (y := y) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (hoff y))
  · have hroot : Continuous (fun y => (NNReal.sqrt (P.modulus y) : ℂ)) := by
      have hc : Continuous P.modulus :=
        (modulusStatement P).1.subtype_mk (fun y => (P.modulus y).property)
      fun_prop
    exact hroot.mul (continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := F) (μ := P.radicalMeasure dg dm) hK hF.continuousOn (fun y q _ => hoff y q)))
  · intro y hy
    have hz : F y = 0 := by
      funext q
      exact by_contra fun h => hy (hmem y q h).1
    change _ * (∫ q, F y q ∂P.radicalMeasure dg dm) = 0
    simp [hz]

end Langlands.TraceFormula.Local.ConstantTerm
