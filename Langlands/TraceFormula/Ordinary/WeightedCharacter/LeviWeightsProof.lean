import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights
import Langlands.LinearAlgebra.GMFamiliesProof
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitIntegral
import Langlands.Global.GMFamilyFieldDescentRoots

/-! # Passing the splitting and descent identities to weighted limits -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a b : Submodule ℝ E}
    {c c' d d' : Finset E → StrongDual ℝ a → ℂ}

namespace LeviWeights

open FieldDescentRoots

/-- Simultaneously avoid all root walls and an extra finite family of hyperplanes. -/
private def directions (R : Finset E) (a : Submodule ℝ E) (s : Finset a) :
    Set (StrongDual ℝ a) :=
  {Λ | OffWalls R a Λ ∧ ∀ v ∈ s, Λ v ≠ 0}

private theorem directions_dense (R : Finset E) {s : Finset a} (hs : (0 : a) ∉ s) :
    Dense (directions R a s) := by
  let T := s ∪ (R.image (restrictedRoot a)).erase 0
  let l (v : a) : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hn (v : a) (hv : v ∈ T) : l v ≠ 0 := by
    have hv' : v ≠ 0 := by
      rintro rfl
      simp [T, hs] at hv
    intro he
    exact (real_inner_self_pos.mpr hv').ne' (DFunLike.congr_fun he (innerSL ℝ v))
  refine (dense_nonzero_forms (V := StrongDual ℝ a) T l hn).mono ?_
  intro Λ hΛ
  refine ⟨fun α hα hne => hΛ _ (Finset.mem_union_right _
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hα⟩)),
    fun v hv => hΛ _ (Finset.mem_union_left _ hv)⟩

private theorem neBot_domain (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    NeBot (𝓝[{Λ : StrongDual ℝ a | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}] 0) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  refine (dense_genericParams (R := R) (b := a)).mono ?_ 0
  intro Λ hΛ S hS
  exact theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl R) hS hΛ

private theorem transfer {z : ℂ} (h : HasWeight R a c' z)
    (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = c' S Λ) :
    HasWeight R a c z := by
  refine Tendsto.congr' ?_ h
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with Λ hΛ
  exact Finset.sum_congr rfl fun S hS => congrArg (· * _) (hΛ S hS).symm

private theorem exists_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamily R a c) : ∃ z, HasWeight R a c z := by
  obtain ⟨f, hf, h⟩ := smoothExtension R a hR ha c hc
  refine ⟨f 0, Tendsto.congr' ?_ (hf.continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)⟩
  exact eventually_nhdsWithin_of_forall h

theorem hasWeight_iff (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamilyGerm R a c) (z : ℂ) : HasWeight R a c z ↔ weight R a c = z := by
  have := neBot_domain hR ha
  obtain ⟨c', hc', he⟩ := hc
  obtain ⟨w, hw⟩ := exists_limit hR ha hc'
  have hw' := transfer hw he
  exact ⟨fun h => Tendsto.limUnder_eq h, fun h =>
    (show w = z from (Tendsto.limUnder_eq hw').symm.trans h) ▸ hw'⟩

theorem face_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamilyGerm R a c) {Q : Finset E} (hQ : Q ∈ faces R a) :
    HasWeight (leviRoots R Q) a (fun S => c (Q ∪ S)) (faceWeight R a c Q) := by
  have h : IsFamilyGerm (leviRoots R Q) a (fun S => c (Q ∪ S)) := by
    obtain ⟨c', hc', he⟩ := hc
    refine ⟨_, isFamily_union hR hQ hc', ?_⟩
    filter_upwards [he] with Λ hΛ
    exact fun S hS => hΛ _ (union_mem_parabolics hR hQ hS)
  exact (hasWeight_iff (isRootSet_leviRoots hR hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ) h _).mpr rfl

private theorem face_rep (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc' : IsFamily R a c')
    (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = c' S Λ)
    {Q : Finset E} (hQ : Q ∈ faces R a) :
    Tendsto (cQM R a c' Q)
      (𝓝[{Λ | ∀ S ∈ parabolics (leviRoots R Q) a, theta a S Λ ≠ 0}] 0)
      (𝓝 (faceWeight R a c Q)) := by
  refine transfer (c := fun S => c' (Q ∪ S)) (face_limit hR ha ⟨_, hc', he⟩ hQ) ?_
  filter_upwards [he] with Λ hΛ
  exact fun S hS => (hΛ _ (union_mem_parabolics hR hQ hS)).symm

private theorem detect (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamily R a c) {s : Finset a} (hs : (0 : a) ∉ s) {z : ℂ}
    (h : Tendsto (cM R a c) (𝓝[directions R a s] 0) (𝓝 z)) : HasWeight R a c z := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (directions_dense R hs 0)
  obtain ⟨w, hw⟩ := exists_limit hR ha hc
  have hsub : directions R a s ⊆ {Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0} :=
    fun _ hΛ _ hS => theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl R) hS hΛ.1
  have he := tendsto_nhds_unique h (Tendsto.mono_left hw (nhdsWithin_mono 0 hsub))
  exact he.symm ▸ hw

theorem central (hR : IsRootSet R) (ha : IsLeviSpace R a) (hc : IsFamilyGerm R a c)
    (h : a = centralSpace R) : weight R a c = c ∅ 0 := by
  have hP : ∅ ∈ parabolics R a := by
    refine mem_parabolics_iff.mpr ⟨0, ⟨a.zero_mem, ?_⟩, posSet_zero.symm⟩
    intro α hα hne
    exfalso
    apply hne
    have hv := restrictedRoot_mem_orthogonal_centralSpace h.ge hα
    rw [← h] at hv
    exact Subtype.ext (inner_self_eq_zero.mp (hv _ (restrictedRoot a α).property))
  apply (hasWeight_iff hR ha hc _).mp
  obtain ⟨c', hc', he⟩ := hc
  rw [he.self_of_nhds _ hP]
  apply transfer _ he
  refine Tendsto.congr' ?_ ((hc'.1 _ hP).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)
  exact Eventually.of_forall fun Λ =>
    (cQM_parabolic hR hP c' Λ).symm.trans (cQM_empty c' Λ)

private theorem face_in_directions (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc' : IsFamily R a c')
    (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = c' S Λ)
    (w : a) (s : Finset a) :
    Tendsto (cQM R a c' (posSet R w)) (𝓝[directions R a s] 0)
      (𝓝 (faceWeight R a c (posSet R w))) := by
  have hQ : posSet R w ∈ faces R a := mem_faces_iff.mpr ⟨w, w.prop, rfl⟩
  exact (face_rep hR ha hc' he hQ).mono_left (nhdsWithin_mono _ fun _ hΛ _ hS =>
    theta_ne_zero_of_offWalls_face hR ha w hS hΛ.1)

theorem splitting (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamilyGerm R a c) (hd : IsFamilyGerm R a d)
    {ξ : E} (hξ : ξ ∈ a ⊓ (centralSpace R)ᗮ) (hreg : RegularDisplacement R a ξ) :
    HasWeight R a (familyMul a c d)
      (∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a,
        (dCoeff R a L₁ L₂ : ℂ) * faceWeight R a c (splittingSection R ξ L₁ L₂).1 *
          faceWeight R a d (splittingSection R ξ L₁ L₂).2) := by
  obtain ⟨c', hc', ec⟩ := hc
  obtain ⟨d', hd', ed⟩ := hd
  obtain ⟨s, hs, he⟩ := alternateSplittingFormula R a hR ha c' d' hc' hd' ξ hξ hreg
  refine transfer (c' := familyMul a c' d') (detect hR ha (isFamily_mul hc' hd') hs ?_) ?_
  · refine Tendsto.congr' (f₁ := fun Λ =>
      ∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a,
        (dCoeff R a L₁ L₂ : ℂ) * cQM R a c' (splittingSection R ξ L₁ L₂).1 Λ *
          cQM R a d' (splittingSection R ξ L₁ L₂).2 Λ) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun Λ hΛ => (he Λ hΛ.2).symm
    refine tendsto_finsetSum _ fun L₁ hL₁ => tendsto_finsetSum _ fun L₂ hL₂ => ?_
    obtain ⟨w₁, hw₁⟩ := splittingSection_fst_face (R := R) (ξ := ξ) (L₂ := L₂)
      (le_of_mem_leviSpaces hL₁)
    obtain ⟨w₂, hw₂⟩ := splittingSection_snd_face (R := R) (ξ := ξ) (L₁ := L₁)
      (le_of_mem_leviSpaces hL₂)
    rw [hw₁, hw₂]
    exact (tendsto_const_nhds.mul (face_in_directions hR ha hc' ec w₁ s)).mul
      (face_in_directions hR ha hd' ed w₂ s)
  · filter_upwards [ec, ed] with Λ hcΛ hdΛ
    intro S hS
    simp only [familyMul, hcΛ S hS, hdΛ S hS]

private theorem extend_zero (a b : Submodule ℝ E) :
    Tendsto (extendParam b a) (𝓝 0) (𝓝 0) := by
  rw [← coe_extendParamL]
  simpa only [map_zero] using (extendParamL b a).continuous.tendsto 0

private theorem descent_term (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hb : IsLeviSpace R b) (hba : b ≤ a)
    (hc' : IsFamily R a c')
    (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = c' S Λ)
    {ξ : E} (hξ : ξ ∈ a ⊓ bᗮ) (hgen : CentreReduction.IsGenericOffset R b (centralSpace R) a ξ)
    (s : Finset b) {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    Tendsto (fun Λ => (dDescent b (centralSpace R) a L : ℂ) *
      cQM R a c' (descentSection R b (centralSpace R) ξ L) (extendParam b a Λ))
      (𝓝[directions R b s] 0) (𝓝 ((dDescent b (centralSpace R) a L : ℂ) *
        faceWeight R a c (descentSection R b (centralSpace R) ξ L))) := by
  by_cases hd : dDescent b (centralSpace R) a L = 0
  · simp only [hd, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  have hz := centralSpace_le_of_isLeviSpace hb
  have hzL := CentreReduction.central_le_of_mem_leviSpaces
    (centralSpace_le_of_isLeviSpace ha) hL
  have hLa := le_of_mem_leviSpaces hL
  obtain ⟨p, ⟨hpL, hpA⟩, -⟩ := existsUnique_descentPoint hz hba hzL hLa hd hξ
  rw [descentSection_eq_posSet hz hba hzL hLa hd hξ hpL hpA]
  have hQ : posSet R p ∈ faces R a := mem_faces_iff.mpr ⟨p, hLa hpL.1, rfl⟩
  have hd' : dDescent b (coarseCenter R b) a L ≠ 0 := by
    rwa [coarseCenter, inf_eq_right.mpr hz]
  refine tendsto_const_nhds.mul ((face_rep hR ha hc' he hQ).comp
    (f := extendParam b a) (tendsto_nhdsWithin_iff.mpr
      ⟨(extend_zero a b).mono_left nhdsWithin_le_nhds, ?_⟩))
  exact eventually_nhdsWithin_of_forall fun Λ hΛ =>
    theta_extendParam_ne_zero hR ha hba hL hd' (hgen L hL hd p hpL hpA) hΛ.1

theorem descent (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : IsFamilyGerm R a c) (hb : IsLeviSpace R b) (hba : b ≤ a)
    {ξ : E} (hξ : ξ ∈ a ⊓ bᗮ) (hgen : CentreReduction.IsGenericOffset R b (centralSpace R) a ξ) :
    HasWeight R b (inducedFamily R b a c)
      (∑ L ∈ leviSpaces R a, (dDescent b (centralSpace R) a L : ℂ) *
        faceWeight R a c (descentSection R b (centralSpace R) ξ L)) := by
  obtain ⟨c', hc', ec⟩ := hc
  obtain ⟨s, hs, he⟩ := descentFormula R b a hR ha hb hba c' hc' ξ hξ hgen
  refine transfer (detect hR hb (isFamily_inducedFamily hR hba hc') hs ?_) ?_
  · exact (tendsto_finsetSum _ fun _ hL => descent_term hR ha hb hba hc' ec hξ hgen s hL).congr'
      (eventually_nhdsWithin_of_forall fun Λ hΛ => (he Λ hΛ.2).symm)
  · filter_upwards [(extend_zero a b).eventually ec] with Λ hΛ
    intro S _
    unfold inducedFamily
    split
    · rename_i h
      exact hΛ _ h.choose_spec.1
    · rfl

end LeviWeights

open LeviWeights in
theorem leviWeights : LeviWeightsStatement.{u} := by
  intro E _ _ _ R a hR ha c hc
  exact ⟨hasWeight_iff hR ha hc, central hR ha hc, fun _ hQ => face_limit hR ha hc hQ,
    fun _ hd _ hξ hreg => splitting hR ha hc hd hξ hreg,
    fun _ hb hba _ hξ hgen => descent hR ha hc hb hba hξ hgen⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
