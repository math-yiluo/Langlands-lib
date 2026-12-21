import Langlands.TraceFormula.Ordinary.OutsideSplitting
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyChamberCoordinates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The face limits of the correction in the comparison of normalizing families -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.OutsideSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- The function supported on the original Levi, with value one there. -/
def unitValues (a L : Submodule ℝ E) : ℂ := if L = a then 1 else 0

theorem tendsto_parameter (R : Finset E) (a : Submodule ℝ E) :
    Tendsto (fun x : a => innerSL ℝ x) (approach R a) (𝓝 (0 : StrongDual ℝ a)) := by
  have h : Continuous (fun x : a => innerSL ℝ x) := by fun_prop
  simpa using (h.tendsto 0).mono_left (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- A smooth family has a limit at each face, possibly depending on the face. -/
theorem exists_face_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {b : Family a} (hb : IsFamily R a b) {y : E} (hy : y ∈ a) :
    ∃ z : ℂ, Tendsto (fun x : a => cQM R a b (posSet R y) (innerSL ℝ x))
      (approach R a) (𝓝 z) := by
  obtain ⟨f, hf, he⟩ := exists_smooth_cQM hR ha hb
  refine ⟨f (posSet R y) 0, (((hf _).continuous.tendsto 0).comp (tendsto_parameter R a)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact he _ (mem_faces_iff.mpr ⟨y, hy, rfl⟩) _ fun _ hS =>
    theta_ne_zero_of_offWalls_face hR ha ⟨y, hy⟩ hS hx

private theorem double_parameter (R : Finset E) (a : Submodule ℝ E) :
    Tendsto (fun x : a => (2 : ℝ) • x) (approach R a) (approach R a) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (fun x : a => (2 : ℝ) • x) := by fun_prop
    simpa using (h.tendsto 0).mono_left (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change OffWalls R a (innerSL ℝ x) at hx
    intro α hα hne
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_ne_zero two_ne_zero (hx α hα hne)

private theorem theta_double {P : Finset E} (Λ : StrongDual ℝ a) :
    theta a P ((2 : ℝ) • Λ) = (2 : ℂ) ^ Fintype.card (simpleRoots a P) * theta a P Λ := by
  unfold theta thetaOf
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

private theorem unit_family (R : Finset E) (a : Submodule ℝ E) :
    IsFamily R a (fun _ _ => 1) := ⟨fun _ _ => contDiff_const, by intros; rfl⟩

/-- The reciprocal theta sum has limit zero on every positive-dimensional relative space. -/
theorem unit_limits (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    HasLimits R a (fun _ _ => 1) (unitValues a) := by
  intro L hL y hy
  obtain ⟨hle, hLevi⟩ := (mem_leviSpaces_iff hR ha L).mp hL
  by_cases h : L = a
  · subst L
    have hp : posSet R y ∈ parabolics R a := mem_parabolics_iff.mpr ⟨y, hy, rfl⟩
    simp only [cQM_parabolic hR hp, unitValues, ite_true]
    exact tendsto_const_nhds
  let R' := leviRoots R (posSet R y)
  have hz : centralSpace R' = L := by
    unfold centralSpace R'
    rw [leviRoots_posSet_eq_filter hR]
    exact (hLevi.eq_leviSpaceOf_of_regular hy).symm
  let n := Module.finrank ℝ (relativeSpace R' a)
  have hn : n ≠ 0 := by
    intro he
    have hb := Submodule.finrank_eq_zero.mp he
    change a ⊓ (centralSpace R')ᗮ = ⊥ at hb
    rw [hz] at hb
    have hs := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [inf_comm, hb, sup_bot_eq] at hs
    exact h hs
  have hy' := hle hy.1
  have hc (S : Finset E) (hS : S ∈ parabolics R' a) : Fintype.card (simpleRoots a S) = n :=
    (Module.finrank_eq_card_basis (chamberBasis (isRootSet_leviRoots_posSet hR y)
      (isLeviSpace_leviRoots ha ⟨y, hy'⟩) hS)).symm
  obtain ⟨z, ht⟩ := exists_face_limit hR ha (unit_family R a) hy'
  have he : z * (2 : ℂ) ^ n = z := by
    apply tendsto_nhds_unique (((ht.comp (double_parameter R a)).mul_const ((2 : ℂ) ^ n)))
    apply ht.congr'
    filter_upwards with x
    simp only [Function.comp_apply, cQM, map_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [theta_double, hc S hS, mul_inv_rev, one_mul, one_mul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  have hn' : (2 : ℂ) ^ n ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hn).ne'
  have he' : z = 0 := (mul_eq_zero.mp (show z * ((2 : ℂ) ^ n - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hn')
  simpa [unitValues, h, he'] using ht

/-- With opposite rank-one ratios reciprocal, this is the quotient of the
half-shift family by the fixed-parabolic family for one root of the fixed chamber. -/
def correctionFactor (a : Submodule ℝ E) (α : E) (f : ℝ → ℂ) : Family a :=
  fun S Λ =>
    let t := Λ (restrictedRoot a α)
    if α ∈ S then f (t / 2) else f t / f (t / 2)

/-- Product of the rank-one corrections over the fixed chamber. -/
def correction (a : Submodule ℝ E) (P : Finset E) (f : E → ℝ → ℂ) : Family a :=
  fun S Λ => ∏ α ∈ P, correctionFactor a α (f α) S Λ

private def wallTerm (a : Submodule ℝ E) (α : E) : Family a :=
  fun S Λ => if α ∈ S then 0 else (Λ (restrictedRoot a α) : ℂ)

private theorem mul_wallTerm {b : Family a} (hb : IsFamily R a b)
    {α : E} (hα : α ∈ R) : IsFamily R a (familyMul a b (wallTerm a α)) := by
  constructor
  · intro S hS
    apply (hb.1 S hS).mul
    unfold wallTerm
    by_cases h : α ∈ S
    · simp only [h, ite_true]
      exact contDiff_const
    · have he : ContDiff ℝ ∞ (fun Λ : StrongDual ℝ a => Λ (restrictedRoot a α)) :=
        contDiff_id.clm_apply contDiff_const
      simpa [h, Function.comp_def] using (Complex.ofRealCLM.contDiff.comp he)
  · intro S hS S' hS' v hv Λ hΛ
    simp only [familyMul, hb.2 S hS S' hS' v hv Λ hΛ, wallTerm]
    by_cases he : ∃ t : ℝ, restrictedRoot a α = t • v
    · obtain ⟨t, ht⟩ := he
      simp [ht, hΛ]
    · simp [hv.2.2 α hα (not_exists.mp he)]

/-- The two branches have the same first derivative at zero. -/
theorem correction_slope {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 1) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (f t / f (t / 2) - f (t / 2))) (𝓝[≠] 0) (𝓝 0) := by
  have hh : HasDerivAt (fun t : ℝ => f (t / 2)) ((1 / 2 : ℝ) • deriv f 0) 0 :=
    hf.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).div_const 2) (by simp)
  have hd : HasDerivAt (fun t : ℝ => f t / f (t / 2) - f (t / 2)) 0 0 := by
    convert (hf.hasDerivAt.fun_div hh (by simp [h0])).sub hh using 1
    simp [h0, Complex.real_smul]
    ring
  simpa [Complex.real_smul, h0] using hd.tendsto_slope_zero

private theorem correctionFactor_decomp (α : E) (f : ℝ → ℂ) (S : Finset E)
    (Λ : StrongDual ℝ a) (ht : Λ (restrictedRoot a α) ≠ 0) :
    let t := Λ (restrictedRoot a α)
    correctionFactor a α f S Λ =
      f (t / 2) + ((t : ℂ)⁻¹ * (f t / f (t / 2) - f (t / 2))) * wallTerm a α S Λ := by
  by_cases h : α ∈ S
  · simp [correctionFactor, wallTerm, h]
  · have ht' := Complex.ofReal_ne_zero.mpr ht
    simp only [correctionFactor, wallTerm, h, ↓reduceIte]
    rw [mul_comm _ (Λ (restrictedRoot a α) : ℂ), ← mul_assoc, mul_inv_cancel₀ ht',
      one_mul, add_sub_cancel]

private theorem correction_preserves (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (P : Finset E) (hp : ∀ α ∈ P, α ∈ R ∧ restrictedRoot a α ≠ 0)
    (f : E → ℝ → ℂ) (hf : ∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1)
    {y : E} (hy : y ∈ a) {b : Family a} (hb : IsFamily R a b) {z : ℂ}
    (ht : Tendsto (fun x : a => cQM R a b (posSet R y) (innerSL ℝ x)) (approach R a) (𝓝 z)) :
    Tendsto (fun x : a => cQM R a (familyMul a b (correction a P f)) (posSet R y)
      (innerSL ℝ x)) (approach R a) (𝓝 z) := by
  induction P using Finset.induction_on generalizing b z with
  | empty => simpa [cQM, correction, familyMul] using ht
  | @insert α P hα ih =>
    obtain ⟨hm, hn⟩ := hp α (Finset.mem_insert_self ..)
    obtain ⟨hd, h0⟩ := hf α (Finset.mem_insert_self ..)
    have hp' := fun β (hβ : β ∈ P) => hp β (Finset.mem_insert_of_mem hβ)
    have hf' := fun β (hβ : β ∈ P) => hf β (Finset.mem_insert_of_mem hβ)
    have hb' := mul_wallTerm hb hm
    obtain ⟨w, hw⟩ := exists_face_limit hR ha hb' hy
    let t (x : a) := innerSL ℝ x (restrictedRoot a α)
    have htn : Tendsto t (approach R a) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous t := by unfold t; fun_prop
        simpa [t] using (hc.tendsto 0).mono_left
          (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact hx α hm hn
    have ht0 := htn.mono_right nhdsWithin_le_nhds
    have hhalf : Tendsto (fun x => f α (t x / 2)) (approach R a) (𝓝 1) := by
      rw [← h0]
      exact hd.continuousAt.tendsto.comp (by simpa using ht0.div_const 2)
    have ht' := (hhalf.mul (ih hp' hf' hb ht)).add
      (((correction_slope hd h0).comp htn).mul (ih hp' hf' hb' hw))
    rw [one_mul, zero_mul, add_zero] at ht'
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [cQM, familyMul, correction, Finset.prod_insert hα, Finset.mul_sum,
      ← Finset.sum_add_distrib, Function.comp_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [correctionFactor_decomp α _ _ _ (hx α hm hn)]
    dsimp only [t]
    ring

theorem correction_limits (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {P : Finset E} (hP : P ∈ parabolics R a)
    (f : E → ℝ → ℂ) (hf : ∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1) :
    HasLimits R a (correction a P f) (unitValues a) := by
  have hp : ∀ α ∈ P, α ∈ R ∧ restrictedRoot a α ≠ 0 := by
    obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hP
    intro α hα
    obtain ⟨hm, hpos⟩ := mem_posSet.mp hα
    exact ⟨hm, fun he => hpos.ne' ((restrictedRoot_eq_zero_iff_forall_inner a α).mp he x hx.1)⟩
  intro L hL y hy
  have hy' := ((mem_leviSpaces_iff hR ha L).mp hL).1 hy.1
  simpa [cQM, familyMul] using correction_preserves hR ha P hp f hf hy' (unit_family R a)
    (unit_limits hR ha L hL y hy)

/-- Fixed-parabolic global family when the shift ratio in the positive
direction of `P` is `f α` and its opposite is reciprocal. -/
def fixedShift (a : Submodule ℝ E) (P : Finset E) (f : E → ℝ → ℂ) : Family a :=
  fun S Λ => ∏ α ∈ P, if α ∈ S then 1 else (f α (Λ (restrictedRoot a α)))⁻¹

/-- The corresponding global half-shift family. -/
def halfShift (a : Submodule ℝ E) (P : Finset E) (f : E → ℝ → ℂ) : Family a :=
  fun S Λ => ∏ α ∈ P, let r := f α (Λ (restrictedRoot a α) / 2)
    if α ∈ S then r else r⁻¹

theorem halfShift_eq (R : Finset E) (a : Submodule ℝ E) (P : Finset E)
    (f : E → ℝ → ℂ) (hf : ∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1) :
    ∀ᶠ x in approach R a, ∀ S, halfShift a P f S (innerSL ℝ x) =
      fixedShift a P f S (innerSL ℝ x) * correction a P f S (innerSL ℝ x) := by
  have hn : ∀ᶠ x in approach R a, ∀ α ∈ P, f α (innerSL ℝ x (restrictedRoot a α)) ≠ 0 := by
    refine (eventually_all_finset P).mpr fun α hα => ?_
    obtain ⟨hd, h0⟩ := hf α hα
    have hc : Continuous (fun x : a => innerSL ℝ x (restrictedRoot a α)) := by fun_prop
    have ht : Tendsto (fun x : a => innerSL ℝ x (restrictedRoot a α)) (approach R a) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact (hd.continuousAt.tendsto.comp ht).eventually_ne (by simp [h0])
  filter_upwards [hn] with x hx S
  unfold fixedShift correction halfShift
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα => ?_
  by_cases h : α ∈ S
  · simp [h, correctionFactor]
  · simp only [h, correctionFactor, ↓reduceIte, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ (hx α hα), one_mul]

/-- Isolate the outside coefficient using the global rank-one functional equation
in reciprocal form, the local-times-outside factorization and the face limits. -/
theorem recursion_of_halfShift {P : Finset E} {f : E → ℝ → ℂ}
    {c d : Family a} {p q p' : Submodule ℝ E → ℂ}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hf : ∀ α ∈ P, DifferentiableAt ℝ (f α) 0 ∧ f α 0 = 1)
    (hc : HasLimits R a c p) (hd : HasLimits R a d q)
    (hg : HasLimits R a (fixedShift a P f) p') (hqa : q a = 1)
    (h : ∀ᶠ x in approach R a, ∀ S ∈ parabolics R a,
      c S (innerSL ℝ x) * d S (innerSL ℝ x) = halfShift a P f S (innerSL ℝ x)) :
    p (centralSpace R) = p' (centralSpace R) -
      ∑ U ∈ (leviSpaces R a).erase (centralSpace R), ∑ W ∈ leviSpaces R a,
        (dCoeff R a U W : ℂ) * p U * q W := by
  refine recursion hR ha hc hd hg (correction_limits hR ha hP f hf) ?_ hqa
    (by simp [unitValues]) (fun W _ hW => by simp [unitValues, hW])
  filter_upwards [h, halfShift_eq R a P f hf] with x hx hx' S hS
  exact (hx S hS).trans (hx' S)

end Langlands.TraceFormula.Ordinary.OutsideSplitting
