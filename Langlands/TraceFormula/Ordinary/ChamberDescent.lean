import Langlands.TraceFormula.Ordinary.ChamberSplitting
import Langlands.TraceFormula.Ordinary.ChamberRatios
import Langlands.LinearAlgebra.GMFamiliesDescentProof

/-! # Descent of the second factor in the splitting formula -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a U W : Submodule ℝ E}

/-- Choose a displacement for descent to `U` whose sections agree with the
second sections of splitting against `U`. -/
theorem compatible_displacement (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hU : U ∈ leviSpaces R a) (ξ : relativeSpace R a) :
    ∃ u ∈ a ⊓ Uᗮ, (2 : ℝ) • (ξ : E) + u ∈ U ⊓ (centralSpace R)ᗮ := by
  obtain ⟨hu, hlevi⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  let v := (2 : ℝ) • (ξ : E)
  have hv : v ∈ relativeSpace R a := (relativeSpace R a).smul_mem _ ξ.property
  have hp : U.starProjection v ∈ U := (U.orthogonalProjectionOnto v).property
  have ho := U.sub_starProjection_mem_orthogonal v
  refine ⟨-(v - U.starProjection v), ⟨a.neg_mem (a.sub_mem hv.1 (hu hp)), Uᗮ.neg_mem ho⟩, ?_⟩
  change v + -(v - U.starProjection v) ∈ _
  rw [← sub_eq_add_neg, sub_sub_cancel]
  refine ⟨hp, ?_⟩
  have h := Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hlevi) ho
  have h' := (centralSpace R)ᗮ.sub_mem hv.2 h
  rw [sub_sub_cancel] at h'
  exact h'

theorem extend_offWalls (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hU : U ∈ leviSpaces R a) (hW : W ∈ leviSpaces R a) (h : dCoeff R a U W ≠ 0)
    {Λ : StrongDual ℝ U} (hΛ : OffWalls R U Λ) :
    OffWalls (subsystem R W) a (extendParam U a Λ) := by
  obtain ⟨hu, hleviu⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  obtain ⟨hw, hleviw⟩ := (mem_leviSpaces_iff hR ha W).mp hW
  have hdis := ((measureFactor_ne_zero_iff
    (inf_le_inf_left a (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hleviu)))
    (inf_le_inf_left a (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hleviw)))).mp h).1
  intro α hα hn
  change Λ (restrictedRoot U (restrictedRoot a α : E)) ≠ 0
  rw [restrictedRoot_nested hu]
  apply hΛ α (Finset.mem_filter.mp hα).1
  intro he
  apply hn
  apply Subtype.ext
  exact Submodule.disjoint_def.mp hdis (restrictedRoot a α : E)
    ⟨(restrictedRoot a α).property, active_mem hu (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hα).1, he⟩ : α ∈ subsystem R U)⟩
    ⟨(restrictedRoot a α).property, active_mem hw hα⟩

variable {d : Family a}

/-- Weighted value of the induced family on a coarser Levi space. -/
def inducedValue (R : Finset E) (a : Submodule ℝ E) (d : Family a)
    (U : Submodule ℝ E) : ℂ := coefficient R U (inducedFamily R U a d)

theorem extended_face_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hU : U ∈ leviSpaces R a) (hW : W ∈ leviSpaces R a) (h : dCoeff R a U W ≠ 0)
    (hd : IsFamily R a d) {y : E} (hy : IsRegular R W y) :
    ∃ z : ℂ,
      Tendsto (fun x : a => cQM R a d (posSet R y) (innerSL ℝ x)) (approach R a) (𝓝 z) ∧
      Tendsto (fun x : U => cQM R a d (posSet R y) (extendParam U a (innerSL ℝ x)))
        (approach R U) (𝓝 z) := by
  have hya := ((mem_leviSpaces_iff hR ha W).mp hW).1 hy.1
  have hyf : posSet R y ∈ faces R a := mem_faces_iff.mpr ⟨y, hya, rfl⟩
  obtain ⟨f, hf, he⟩ := exists_smooth_cQM hR ha hd
  refine ⟨f (posSet R y) 0, ?_, ?_⟩
  · refine (((hf _).continuous.tendsto 0).comp (inner_approach R a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact he _ hyf _ fun _ hS => theta_ne_zero_of_offWalls_face hR ha ⟨y, hya⟩ hS hx
  · have ht : Tendsto (extendParam U a) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero, coe_extendParamL] using (extendParamL U a).continuous.tendsto 0
    refine (((hf _).continuous.tendsto 0).comp (ht.comp (inner_approach R U))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have ho := extend_offWalls hR ha hU hW h (show OffWalls R U (innerSL ℝ x) from hx)
    rw [subsystem_eq hR hy] at ho
    exact he _ hyf _ fun _ hS => theta_ne_zero_of_offWalls (isRootSet_leviRoots hR hyf)
      (isLeviSpace_leviRoots_of_mem_faces hR ha hyf) (Finset.Subset.refl _) hS ho

theorem induced_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hU : U ∈ leviSpaces R a) :
    Tendsto (fun x : U => cM R U (inducedFamily R U a d) (innerSL ℝ x))
      (approach R U) (𝓝 (inducedValue R a d U)) := by
  obtain ⟨hu, hlevi⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  obtain ⟨z, hz⟩ := exists_face_limit hR hlevi (isFamily_inducedFamily hR hu hd) U.zero_mem
  simp only [posSet_zero, cQM, leviRoots_empty, Finset.empty_union] at hz
  change Tendsto (fun x : U => cM R U (inducedFamily R U a d) (innerSL ℝ x))
    (approach R U) (𝓝 z) at hz
  rw [inducedValue, coefficient, hz.limUnder_eq]
  exact hz

private def faceValue (R : Finset E) (a : Submodule ℝ E) (d : Family a) (Q : Finset E) : ℂ :=
  limUnder (approach R a) (fun x : a => cQM R a d Q (innerSL ℝ x))

private theorem descent_sum (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hd : IsFamily R a d) (hU : U ∈ leviSpaces R a)
    (ξ : relativeSpace R a) (hξ : RegularDisplacement R a ξ) :
    inducedValue R a d U = ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) *
      faceValue R a d (splittingSection R ξ U W).2 := by
  obtain ⟨hu, hlevi⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  obtain ⟨u, hub, huv⟩ := compatible_displacement hR ha hU ξ
  have hreg : ∀ W ∈ leviSpaces R a, dDescent U (centralSpace R) a W ≠ 0 →
      ∀ p : E, p ∈ W ⊓ (centralSpace R)ᗮ → p - u ∈ U ⊓ (centralSpace R)ᗮ →
        IsRegular R W p := by
    intro W hW hn p hp hpu
    have h₁ := (U ⊓ (centralSpace R)ᗮ).add_mem huv hpu
    exact (hξ U hU W hW hn _ p h₁ hp (by abel)).2
  obtain ⟨T, hT, ht⟩ := descentFormula R U a hR ha hlevi hu d hd u hub hreg
  let B := T ∪ (R.image (restrictedRoot U)).erase 0
  have : (regular B).NeBot := regular_neBot (by simp [B, hT])
  have hb : regular B ≤ approach R U := by
    apply nhdsWithin_mono
    intro x hx α hα hn
    exact hx _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨hn, Finset.mem_image_of_mem _ hα⟩))
  refine tendsto_nhds_unique ((induced_limit hR ha hd hU).mono_left hb) ?_
  have he : (fun x : U => cM R U (inducedFamily R U a d) (innerSL ℝ x)) =ᶠ[regular B]
      (fun x : U => ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) *
        cQM R a d (descentSection R U (centralSpace R) u W) (extendParam U a (innerSL ℝ x))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ht _ fun e he => hx e (Finset.mem_union_left _ he)
  apply Tendsto.congr' he.symm
  refine tendsto_finsetSum _ fun W hW => ?_
  by_cases hn : dCoeff R a U W = 0
  · simp only [hn, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  obtain ⟨hw, hwlevi⟩ := (mem_leviSpaces_iff hR ha W).mp hW
  obtain ⟨h₁, h₂, heq⟩ := splitPoint_spec hR ha hU hW hn ξ
  obtain ⟨_, h₂'⟩ := hξ U hU W hW hn _ _ h₁ h₂ heq
  have hp := (U ⊓ (centralSpace R)ᗮ).sub_mem h₁ huv
  rw [heq, sub_add_eq_sub_sub, sub_sub_cancel] at hp
  rw [descentSection_eq_posSet (centralSpace_le_of_isLeviSpace hlevi) hu
    (centralSpace_le_of_isLeviSpace hwlevi) hw hn hub h₂ hp,
    splittingSection_eq_of_unique h₁ h₂ heq
      (fun _ _ h₁ h₂ h₃ => splitPoint_eq hR ha hU hW hn ξ h₁ h₂ h₃)]
  obtain ⟨z, hz, hz'⟩ := extended_face_limit hR ha hU hW hn hd h₂'
  simp only [faceValue, hz.limUnder_eq]
  exact tendsto_const_nhds.mul (hz'.mono_left hb)

/-- If the first factor has Levi-dependent face limits, the limit of the
product uses the ordinary weighted values of the induced second family. -/
theorem product_induced (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {c : Family a} {p : Submodule ℝ E → ℂ} (hc : HasLimits R a c p) (hd : IsFamily R a d) :
    Tendsto (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) (approach R a)
      (𝓝 (∑ U ∈ leviSpaces R a, p U * inducedValue R a d U)) := by
  obtain ⟨x, hx⟩ := exists_regular_point R a
  obtain ⟨ξ, hreg, -⟩ := exists_generic_displacement hR ha
    (mem_parabolics_iff.mpr ⟨x, hx, rfl⟩)
  have he : (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) =ᶠ[approach R a]
      (fun x : a => ∑ U ∈ leviSpaces R a, ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) *
        cQM R a c (splittingSection R ξ U W).1 (innerSL ℝ x) *
        cQM R a d (splittingSection R ξ U W).2 (innerSL ℝ x)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact splitting_at_parameter hR ha c d ξ hreg hy
  apply Tendsto.congr' he.symm
  refine tendsto_finsetSum _ fun U hU => ?_
  rw [descent_sum hR ha hd hU ξ hreg, Finset.mul_sum]
  refine tendsto_finsetSum _ fun W hW => ?_
  by_cases hn : dCoeff R a U W = 0
  · simp only [hn, Complex.ofReal_zero, zero_mul, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨h₁, h₂, heq⟩ := splitPoint_spec hR ha hU hW hn ξ
  obtain ⟨h₁', h₂'⟩ := hreg U hU W hW hn _ _ h₁ h₂ heq
  rw [splittingSection_eq_of_unique h₁ h₂ heq
    (fun _ _ h₁ h₂ h₃ => splitPoint_eq hR ha hU hW hn ξ h₁ h₂ h₃)]
  obtain ⟨z, hz, -⟩ := extended_face_limit hR ha hU hW hn hd h₂'
  simp only [faceValue, hz.limUnder_eq]
  rw [mul_left_comm, ← mul_assoc]
  exact (tendsto_const_nhds.mul (hc U hU _ h₁')).mul hz

end Langlands.TraceFormula.Ordinary.ChamberSplitting
