import Langlands.LinearAlgebra.GMFamilySplittingDisplacement

/-! # Splitting scalar normalizing families at the origin -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.OutsideSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

abbrev Family (a : Submodule ℝ E) := Finset E → StrongDual ℝ a → ℂ

/-- Approach the origin through imaginary parameters avoiding restricted-root walls. -/
def approach (R : Finset E) (a : Submodule ℝ E) : Filter a :=
  𝓝[{x : a | OffWalls R a (innerSL ℝ x)}] 0

instance approach_neBot (R : Finset E) (a : Submodule ℝ E) : (approach R a).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  refine closure_mono ?_ (dense_inner_ne_zero ((R.image (restrictedRoot a)).erase 0) (by simp) 0)
  intro x hx α hα hne
  have hv := hx _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hα⟩)
  rw [innerSL_apply_apply, real_inner_comm] at hv
  exact hv

/-- At one point off the walls, arbitrary chamber values come from a smooth family. -/
theorem interpolate (hR : IsRootSet R) (ha : IsLeviSpace R a) {Λ : StrongDual ℝ a}
    (hΛ : OffWalls R a Λ) (c : Family a) :
    ∃ b : Family a, IsFamily R a b ∧ (∀ S, Continuous (b S)) ∧ ∀ S, b S Λ = c S Λ := by
  let T := (R.image (restrictedRoot a)).erase 0
  let p (Ξ : StrongDual ℝ a) : ℂ := ∏ v ∈ T, (Ξ v : ℂ)
  have hp : ContDiff ℝ ∞ p := by
    refine contDiff_prod fun v _ => ?_
    have he : ContDiff ℝ ∞ (fun Ξ : StrongDual ℝ a => Ξ v) :=
      contDiff_id.clm_apply contDiff_const
    exact Complex.ofRealCLM.contDiff.comp he
  have hn : p Λ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
    obtain ⟨hv, hmem⟩ := Finset.mem_erase.mp hv
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hmem
    exact Complex.ofReal_ne_zero.mpr (hΛ α hα hv)
  let b : Family a := fun S Ξ => (c S Λ / p Λ) * p Ξ
  have hb (S : Finset E) : ContDiff ℝ ∞ (b S) := contDiff_const.mul hp
  refine ⟨b, ⟨fun S _ => hb S, ?_⟩, fun S => (hb S).continuous, fun S => div_mul_cancel₀ _ hn⟩
  intro S hS S' _ v hadj Ξ hz
  have hv : v ≠ 0 := (linearIndependent_simpleRoots hR ha hS).ne_zero ⟨v, hadj.1⟩
  obtain ⟨α, hα, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hadj.1).1
  have hs : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hm : v ∈ T := Finset.mem_erase.mpr ⟨hv, Finset.mem_image.mpr ⟨α, hs hα, he⟩⟩
  have hz' : p Ξ = 0 := Finset.prod_eq_zero hm (by simp [hz])
  simp [b, hz']

theorem splitting_at_parameter (hR : IsRootSet R) (ha : IsLeviSpace R a) (c d : Family a)
    (ξ : relativeSpace R a) (hreg : RegularDisplacement R a (ξ : E))
    {y : a} (hy : OffWalls R a (innerSL ℝ y)) :
    cM R a (familyMul a c d) (innerSL ℝ y) =
      ∑ U ∈ leviSpaces R a, ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) *
        cQM R a c (splittingSection R (ξ : E) U W).1 (innerSL ℝ y) *
        cQM R a d (splittingSection R (ξ : E) U W).2 (innerSL ℝ y) := by
  obtain ⟨b, hb, hbc, hbe⟩ := interpolate hR ha hy c
  obtain ⟨e, he, hec, hee⟩ := interpolate hR ha hy d
  simpa only [cM, cQM, familyMul, hbe, hee] using
    alternateSplitting_of_offWalls hR ha hb he hbc hec ξ hreg hy

/-- Limits of all the restrictions exist and depend only on the Levi of the face. -/
def HasLimits (R : Finset E) (a : Submodule ℝ E) (c : Family a) (p : Submodule ℝ E → ℂ) : Prop :=
  ∀ L ∈ leviSpaces R a, ∀ y, IsRegular R L y →
    Tendsto (fun x : a => cQM R a c (posSet R y) (innerSL ℝ x)) (approach R a) (𝓝 (p L))

/-- The double sum with Arthur's splitting determinants. -/
def convolution (R : Finset E) (a : Submodule ℝ E) (p q : Submodule ℝ E → ℂ) : ℂ :=
  ∑ U ∈ leviSpaces R a, ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) * p U * q W

variable {c d : Family a} {p q : Submodule ℝ E → ℂ}

/-- Splitting at zero for the product of two families with Levi-dependent limits. -/
theorem HasLimits.split (hc : HasLimits R a c p) (hd : HasLimits R a d q)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    Tendsto (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) (approach R a)
      (𝓝 (convolution R a p q)) := by
  obtain ⟨x, hx⟩ := exists_regular_point R a
  obtain ⟨ξ, hreg, -⟩ := exists_generic_displacement hR ha
    (mem_parabolics_iff.mpr ⟨x, hx, rfl⟩)
  have he : (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x)) =ᶠ[approach R a]
      (fun x : a => ∑ U ∈ leviSpaces R a, ∑ W ∈ leviSpaces R a, (dCoeff R a U W : ℂ) *
        cQM R a c (splittingSection R (ξ : E) U W).1 (innerSL ℝ x) *
        cQM R a d (splittingSection R (ξ : E) U W).2 (innerSL ℝ x)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact splitting_at_parameter hR ha c d ξ hreg hy
  apply Tendsto.congr' he.symm
  unfold convolution
  refine tendsto_finsetSum _ fun U hU => tendsto_finsetSum _ fun W hW => ?_
  by_cases h : dCoeff R a U W = 0
  · simp only [h, Complex.ofReal_zero, zero_mul]
    exact tendsto_const_nhds
  obtain ⟨hu, hw, heq⟩ := splitPoint_spec hR ha hU hW h ξ
  obtain ⟨hu', hw'⟩ := hreg U hU W hW h _ _ hu hw heq
  rw [splittingSection_eq_of_unique hu hw heq
    (fun _ _ h₁ h₂ h₃ => splitPoint_eq hR ha hU hW h ξ h₁ h₂ h₃)]
  exact (tendsto_const_nhds.mul (hc U hU _ hu')).mul (hd W hW _ hw')

/-- The limit in (3.8), used with a proof of convergence through `approach R a`. -/
def coefficient (R : Finset E) (a : Submodule ℝ E) (c : Family a) : ℂ :=
  limUnder (approach R a) (fun x : a => cM R a c (innerSL ℝ x))

theorem coefficient_mul (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : HasLimits R a c p) (hd : HasLimits R a d q) :
    coefficient R a (familyMul a c d) = convolution R a p q :=
  (hc.split hd hR ha).limUnder_eq

/-- Splitting products that agree as germs at zero gives equal determinant sums. -/
theorem convolution_eq {c' d' : Family a} {p' q' : Submodule ℝ E → ℂ}
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : HasLimits R a c p) (hd : HasLimits R a d q)
    (hc' : HasLimits R a c' p') (hd' : HasLimits R a d' q')
    (h : ∀ᶠ x in approach R a, ∀ S ∈ parabolics R a,
      c S (innerSL ℝ x) * d S (innerSL ℝ x) = c' S (innerSL ℝ x) * d' S (innerSL ℝ x)) :
    convolution R a p q = convolution R a p' q' := by
  apply tendsto_nhds_unique (hc.split hd hR ha)
  apply (hc'.split hd' hR ha).congr'
  filter_upwards [h] with x hx
  exact Finset.sum_congr rfl fun S hS => congrArg (· * _) (hx S hS).symm

theorem eq_self_of_central (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {W : Submodule ℝ E} (hW : W ∈ leviSpaces R a)
    (hd : dCoeff R a (centralSpace R) W ≠ 0) : W = a := by
  obtain ⟨hle, hL⟩ := (mem_leviSpaces_iff hR ha W).mp hW
  have hw : a ⊓ Wᗮ ≤ a ⊓ (centralSpace R)ᗮ :=
    inf_le_inf_left _ (Submodule.orthogonal_le (centralSpace_le_of_isLeviSpace hL))
  obtain ⟨hdis, -⟩ := (measureFactor_ne_zero_iff le_rfl hw).mp hd
  have hw0 : a ⊓ Wᗮ = ⊥ := eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot ℝ).mpr ((Submodule.disjoint_def.mp hdis) x (hw hx) hx)
  have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
  rw [inf_comm, hw0, sup_bot_eq] at hsup
  exact hsup

theorem eq_central_of_self (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {U : Submodule ℝ E} (hU : U ∈ leviSpaces R a)
    (hd : dCoeff R a U a ≠ 0) : U = centralSpace R := by
  obtain ⟨hle, hL⟩ := (mem_leviSpaces_iff hR ha U).mp hU
  have hz := centralSpace_le_of_isLeviSpace hL
  have hu : a ⊓ Uᗮ ≤ a ⊓ (centralSpace R)ᗮ := inf_le_inf_left _ (Submodule.orthogonal_le hz)
  have hw : a ⊓ aᗮ ≤ a ⊓ (centralSpace R)ᗮ := by
    rw [Submodule.inf_orthogonal_eq_bot]
    exact bot_le
  obtain ⟨-, he⟩ := (measureFactor_ne_zero_iff hu hw).mp hd
  rw [Submodule.inf_orthogonal_eq_bot, sup_bot_eq] at he
  have hs := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hz.trans hle)
  rw [inf_comm, ← he] at hs
  have hzero : U ⊓ (a ⊓ Uᗮ) = ⊥ := by rw [← inf_assoc, inf_eq_left.mpr hle,
    Submodule.inf_orthogonal_eq_bot]
  have he' := congrArg (U ⊓ ·) hs
  rw [inf_comm U, sup_inf_assoc_of_le _ hz, inf_comm _ U, hzero, sup_bot_eq,
    inf_eq_left.mpr hle] at he'
  exact he'.symm

/-- Separate the unique nonzero pair with first Levi equal to the ambient group. -/
theorem convolution_main (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (p q : Submodule ℝ E → ℂ) :
    convolution R a p q = p (centralSpace R) * q a +
      ∑ U ∈ (leviSpaces R a).erase (centralSpace R), ∑ W ∈ leviSpaces R a,
        (dCoeff R a U W : ℂ) * p U * q W := by
  unfold convolution
  rw [← Finset.add_sum_erase _ _ (centralSpace_mem_leviSpaces hR ha)]
  congr 1
  rw [Finset.sum_eq_single_of_mem a (self_mem_leviSpaces hR ha)]
  · simp [dCoeff_centralSpace_self]
  · intro W hW hne
    have hz := not_ne_iff.mp (mt (eq_self_of_central hR ha hW) hne)
    simp [hz]

theorem convolution_unit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (p q : Submodule ℝ E → ℂ) (hqa : q a = 1)
    (hq : ∀ W ∈ leviSpaces R a, W ≠ a → q W = 0) :
    convolution R a p q = p (centralSpace R) := by
  rw [convolution_main hR ha, hqa, mul_one]
  suffices (∑ U ∈ (leviSpaces R a).erase (centralSpace R), ∑ W ∈ leviSpaces R a,
      (dCoeff R a U W : ℂ) * p U * q W) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun U hU => Finset.sum_eq_zero fun W hW => ?_
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hU
  by_cases he : W = a
  · have hz := not_ne_iff.mp (mt (eq_central_of_self hR ha hmem) hne)
    simp [he, hz]
  · simp [hq W hW he]

/-- The subtraction on p. 44. The outside factor comes first in the product. -/
theorem recursion {c' d' : Family a} {p' q' : Submodule ℝ E → ℂ}
    (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : HasLimits R a c p) (hd : HasLimits R a d q)
    (hc' : HasLimits R a c' p') (hd' : HasLimits R a d' q')
    (h : ∀ᶠ x in approach R a, ∀ S ∈ parabolics R a,
      c S (innerSL ℝ x) * d S (innerSL ℝ x) = c' S (innerSL ℝ x) * d' S (innerSL ℝ x))
    (hqa : q a = 1) (hqa' : q' a = 1) (hq' : ∀ W ∈ leviSpaces R a, W ≠ a → q' W = 0) :
    p (centralSpace R) = p' (centralSpace R) -
      ∑ U ∈ (leviSpaces R a).erase (centralSpace R), ∑ W ∈ leviSpaces R a,
        (dCoeff R a U W : ℂ) * p U * q W := by
  have he := convolution_eq hR ha hc hd hc' hd' h
  rw [convolution_unit hR ha _ _ hqa' hq', convolution_main hR ha, hqa, mul_one] at he
  exact eq_sub_iff_add_eq.mpr he

end Langlands.TraceFormula.Ordinary.OutsideSplitting
