import Langlands.TraceFormula.Ordinary.OutsideSplitting
import Langlands.LinearAlgebra.GMFamiliesSplittingProof
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis

/-! # Single-Levi splitting of a product with scalar outside factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Approach the origin away from a finite list of exceptional hyperplanes. -/
def regular (B : Finset a) : Filter a :=
  𝓝[{x : a | ∀ e ∈ B, innerSL ℝ x e ≠ 0}] 0

omit [FiniteDimensional ℝ E] in
theorem regular_neBot {B : Finset a} (hB : (0 : a) ∉ B) : (regular B).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  refine closure_mono ?_ (dense_inner_ne_zero B hB 0)
  intro x hx e he
  rw [innerSL_apply_apply, real_inner_comm]
  exact hx e he

omit [FiniteDimensional ℝ E] in
theorem regular_mono {B T : Finset a} (h : B ⊆ T) : regular T ≤ regular B :=
  nhdsWithin_mono _ fun _ hx e he => hx e (h he)

/-- The normalized family may have different prime terms at different
faces with the same Levi. -/
def PrimeLimits (R : Finset E) (a : Submodule ℝ E) (d : Family a) (q : Finset E → ℂ) : Prop :=
  ∃ B : Finset a, (0 : a) ∉ B ∧ ∀ Q ∈ faces R a, Tendsto (fun x : a =>
    dPrime R a d Q (paramProj a (faceSpace R a Q) (innerSL ℝ x))) (regular B) (𝓝 (q Q))

/-- Group the prime terms by their Levi space. -/
def grouped (R : Finset E) (a : Submodule ℝ E) (q : Finset E → ℂ) (L : Submodule ℝ E) : ℂ :=
  ∑ Q ∈ faces R a with faceSpace R a Q = L, q Q

omit [FiniteDimensional ℝ E] in
theorem group_by_levi (R : Finset E) (a : Submodule ℝ E) (p : Submodule ℝ E → ℂ) (q : Finset E → ℂ) :
    ∑ Q ∈ faces R a, p (faceSpace R a Q) * q Q =
      ∑ L ∈ leviSpaces R a, p L * grouped R a q L := by
  have hm : ∀ Q ∈ faces R a, faceSpace R a Q ∈ leviSpaces R a :=
    fun _ hQ => Finset.mem_image_of_mem _ hQ
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [grouped, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2]

variable {c d : Family a} {p : Submodule ℝ E → ℂ} {q : Finset E → ℂ}

theorem face_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : HasLimits R a c p) {Q : Finset E} (hQ : Q ∈ faces R a) :
    Tendsto (fun x : a => cQM R a c Q (innerSL ℝ x)) (approach R a) (𝓝 (p (faceSpace R a Q))) := by
  have hm : faceSpace R a Q ∈ leviSpaces R a := Finset.mem_image_of_mem _ hQ
  obtain ⟨y, hy, rfl⟩ := mem_faces_iff.mp hQ
  exact hc _ hm y (by rw [faceSpace_posSet_eq hR ha hy]; exact isRegular_leviSpaceOf y)

/-- Split the limit by the intermediate Levi, using only the outside
factor's independence of the parabolic in each Levi. -/
theorem product (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hcf : IsFamily R a c) (hdf : IsFamily R a d) (hc : HasLimits R a c p)
    (hd : PrimeLimits R a d q) {w : ℂ}
    (hw : Tendsto (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) (approach R a) (𝓝 w)) :
    w = ∑ L ∈ leviSpaces R a, p L * grouped R a q L := by
  obtain ⟨B, hB, hb⟩ := hd
  obtain ⟨T, hT, ht⟩ := splittingFormula R a hR ha c d hcf hdf
  let V := (R.image (restrictedRoot a)).erase 0
  let U := B ∪ T ∪ V
  have : (regular U).NeBot := regular_neBot (by simp [U, V, hB, hT])
  have hu : regular U ≤ approach R a := by
    apply nhdsWithin_mono
    intro x hx α hα hn
    exact hx _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨hn, Finset.mem_image_of_mem _ hα⟩))
  have h' : regular U ≤ regular B := regular_mono (by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  rw [← group_by_levi]
  refine tendsto_nhds_unique (hw.mono_left hu) ?_
  have he : (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) =ᶠ[regular U]
      (fun x : a => ∑ Q ∈ faces R a, cQM R a c Q (innerSL ℝ x) *
        dPrime R a d Q (paramProj a (faceSpace R a Q) (innerSL ℝ x))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ht _ fun e he => hx e (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  apply Tendsto.congr' he.symm
  exact tendsto_finsetSum _ fun Q hQ =>
    ((face_limit hR ha hc hQ).mono_left hu).mul ((hb Q hQ).mono_left h')

end Langlands.TraceFormula.Ordinary.ChamberSplitting
