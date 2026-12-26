import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth vector-valued extension by clearing the chamber denominators -/

noncomputable section
open Filter Langlands.GMFamily Classical MeasureTheory
open scoped ContDiff Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

namespace BanachWeight

section Division

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Set V} {p q : V → ℂ}

/-- On `D`, continuous scalar extensions suffice to divide a smooth numerator by `p`. -/
private def Divisor (D : Set V) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : V → ℂ) : Prop :=
  ContDiff ℝ ∞ p ∧ ∀ f g : V → F, (∀ x ∈ D, p x ≠ 0) →
    (∀ L : StrongDual ℂ F, ∃ u : V → ℂ, Continuous u ∧ ∀ x ∈ D, u x = L (f x)) →
    ContDiff ℝ ∞ g → (∀ x ∈ D, g x = p x • f x) →
    ∃ h : V → F, ContDiff ℝ ∞ h ∧ ∀ x ∈ D, h x = f x

private theorem divisor_const (z : ℂ) : Divisor D F (fun _ => z) := by
  refine ⟨contDiff_const, fun f g hn _ hg he => ⟨fun x => z⁻¹ • g x, contDiff_const.smul hg, ?_⟩⟩
  intro x hx
  dsimp only
  rw [he x hx, inv_smul_smul₀ (hn x hx)]

private theorem Divisor.mul (hp : Divisor D F p) (hq : Divisor D F q) :
    Divisor D F (fun x => p x * q x) := by
  refine ⟨hp.1.mul hq.1, fun f g hn hw hg he => ?_⟩
  have hw' (L : StrongDual ℂ F) : ∃ u : V → ℂ, Continuous u ∧ ∀ x ∈ D, u x = L (q x • f x) := by
    obtain ⟨u, hu, heq⟩ := hw L
    refine ⟨fun x => q x * u x, hq.1.continuous.mul hu, fun x hx => ?_⟩
    dsimp only
    rw [heq x hx, map_smul, smul_eq_mul]
  obtain ⟨h, hh, eh⟩ := hp.2 (fun x => q x • f x) g
    (fun x hx => left_ne_zero_of_mul (hn x hx)) hw' hg (fun x hx => by rw [he x hx, mul_smul])
  exact hq.2 f h (fun x hx => right_ne_zero_of_mul (hn x hx)) hw hh eh

private theorem divisor_prod {ι : Type*} (s : Finset ι) (l : ι → V → ℂ)
    (h : ∀ i, Divisor D F (l i)) : Divisor D F (fun x => ∏ i ∈ s, l i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (divisor_const (D := D) (F := F) 1)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i).mul ih

variable [CompleteSpace F]

/-- Banach-valued version of the transverse integral in `GMFamilySmoothDivision`. -/
private theorem divide (l : V →L[ℝ] ℝ) (v : V) (hv : l v ≠ 0)
    {g : V → F} (hg : ContDiff ℝ ∞ g) (hz : ∀ x, l x = 0 → g x = 0) :
    ∃ h : V → F, ContDiff ℝ ∞ h ∧ ∀ x, g x = imaginaryFactor l x • h x := by
  let e := (l v)⁻¹ • v
  have he : l e = 1 := by simp [e, map_smul, smul_eq_mul, hv]
  let base (x : V) := x - l x • e
  have hb (x : V) : l (base x) = 0 := by simp [base, map_smul, he]
  let path (x : V) (t : ℝ) := base x + (t * l x) • e
  have hp : ContDiff ℝ ∞ (fun z : V × ℝ => path z.1 z.2) :=
    (contDiff_fst.sub ((l.contDiff.comp contDiff_fst).smul contDiff_const)).add
      ((contDiff_snd.mul (l.contDiff.comp contDiff_fst)).smul contDiff_const)
  let d (z : V × ℝ) := fderiv ℝ g (path z.1 z.2) e
  have hd : ContDiff ℝ ∞ d :=
    ((hg.fderiv_right (m := ∞) (by simp)).comp hp).clm_apply contDiff_const
  let u (x : V) := ∫ t in (0 : ℝ)..1, d (x, t)
  have hu : ContDiff ℝ ∞ u := Langlands.Analysis.contDiff_intervalIntegral_of_joint hd zero_le_one
  refine ⟨fun x => Complex.I⁻¹ • u x, contDiff_const.smul hu, fun x => ?_⟩
  have hderiv (t : ℝ) : HasDerivAt (fun s => g (path x s)) (l x • d (x, t)) t := by
    have ht : HasDerivAt (path x) (l x • e) t := by
      simpa only [path, id_eq, one_mul] using
        (((hasDerivAt_id t).mul_const (l x)).smul_const e).const_add (base x)
    have h : DifferentiableAt ℝ g (path x t) := hg.contDiffAt.differentiableAt (by simp)
    rw [show l x • d (x, t) = fderiv ℝ g (path x t) (l x • e) from (map_smul _ _ _).symm]
    exact h.hasFDerivAt.comp_hasDerivAt t ht
  have ht : Continuous (fun t : ℝ => d (x, t)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hderiv t)
    ((continuous_const.smul ht).intervalIntegrable 0 1)
  have ends : path x 1 = x ∧ path x 0 = base x := by simp [path, base]
  rw [ends.1, ends.2, hz _ (hb x), sub_zero, intervalIntegral.integral_smul] at hi
  rw [imaginaryFactor, ← mul_smul, mul_comm Complex.I, mul_assoc,
    mul_inv_cancel₀ Complex.I_ne_zero, mul_one, Complex.coe_smul]
  exact hi.symm

private theorem divisor_linear (hD : Dense D) (l : V →L[ℝ] ℝ) :
    Divisor D F (imaginaryFactor l) := by
  refine ⟨contDiff_imaginaryFactor l, fun f g hn hw hg he => ?_⟩
  have hz (x : V) (hx : l x = 0) : g x = 0 := by
    obtain ⟨L, -, hL⟩ := exists_dual_vector'' ℂ (g x)
    obtain ⟨u, hu, eu⟩ := hw L
    have eq : (fun y => L (g y)) = fun y => imaginaryFactor l y * u y := by
      refine Continuous.ext_on hD (L.continuous.comp hg.continuous)
        ((contDiff_imaginaryFactor l).continuous.mul hu) ?_
      intro y hy
      dsimp only
      rw [he y hy, eu y hy, map_smul, smul_eq_mul]
    have h := congrFun eq x
    rw [hL, imaginaryFactor_eq_zero.mpr hx, zero_mul] at h
    exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
  obtain ⟨v, hv⟩ := hD.nonempty
  obtain ⟨h, hh, eh⟩ := divide l v (mt imaginaryFactor_eq_zero.mpr (hn v hv)) hg hz
  refine ⟨h, hh, fun x hx => ?_⟩
  have eq := congrArg ((imaginaryFactor l x)⁻¹ • ·) ((eh x).symm.trans (he x hx))
  simpa only [inv_smul_smul₀ (hn x hx)] using eq

end Division

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : Finset E → StrongDual ℝ a → F}

theorem map_weightedSum (R : Finset E) (a : Submodule ℝ E)
    (c : Finset E → StrongDual ℝ a → F) (L : StrongDual ℂ F) (Λ : StrongDual ℝ a) :
    L (weightedSum R a c Λ) = cM R a (fun S Λ => L (c S Λ)) Λ := by
  rw [weightedSum, map_sum, cM]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

variable [CompleteSpace F]

private theorem divisor_theta (hR : IsRootSet R) (ha : IsLeviSpace R a) (S : Finset E) :
    Divisor (regular R a) F (theta a S) := by
  have hd : Dense (regular R a) := dense_theta_domain hR ha
  unfold theta thetaOf
  apply Divisor.mul (divisor_const _)
  apply divisor_prod
  intro i
  exact divisor_linear (V := StrongDual ℝ a) (F := F) hd (ContinuousLinearMap.apply ℝ ℝ (i : a))

/-- Clear all denominators, using scalar extension only after pairing with a functional. -/
theorem smooth_extension (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hc : ∀ S ∈ parabolics R a, ContDiff ℝ ∞ (c S))
    (hw : ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S T v → ∀ Λ : StrongDual ℝ a, Λ v = 0 → c S Λ = c T Λ) :
    ∃ h : StrongDual ℝ a → F, ContDiff ℝ ∞ h ∧
      ∀ Λ ∈ regular R a, h Λ = weightedSum R a c Λ := by
  let P := parabolics R a
  let m (S : Finset E) (Λ : StrongDual ℝ a) := ∏ T ∈ P.erase S, theta a T Λ
  let g (Λ : StrongDual ℝ a) := ∑ S ∈ P, m S Λ • c S Λ
  have hp (s : Finset (Finset E)) :=
    divisor_prod s (theta a) (fun S => divisor_theta (F := F) hR ha S)
  refine (hp P).2 (weightedSum R a c) g (fun Λ hΛ => Finset.prod_ne_zero_iff.mpr hΛ) ?_ ?_ ?_
  · intro L
    have hf : IsFamily R a (fun S Λ => L (c S Λ)) := by
      refine ⟨fun S hS => ((L.restrictScalars ℝ).contDiff.comp (hc S hS)), ?_⟩
      exact fun S hS T hT v hv Λ hΛ => congrArg L (hw S hS T hT v hv Λ hΛ)
    obtain ⟨u, hu, he⟩ := smoothExtension R a hR ha _ hf
    exact ⟨u, hu.continuous, fun Λ hΛ => (he Λ hΛ).trans (map_weightedSum R a c L Λ).symm⟩
  · exact ContDiff.sum fun S hS => (hp (P.erase S)).1.smul (hc S hS)
  · intro Λ hΛ
    change g Λ = (∏ T ∈ P, theta a T Λ) • weightedSum R a c Λ
    rw [weightedSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← mul_smul, ← Finset.prod_erase_mul _ _ hS, mul_assoc, mul_inv_cancel₀ (hΛ S hS),
      mul_one]

omit [CompleteSpace F] in
private theorem cutoff (hc : SmoothGerm R a c) :
    ∃ d : Finset E → StrongDual ℝ a → F, (∀ S ∈ parabolics R a, ContDiff ℝ ∞ (d S)) ∧
      (∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a,
        IsAdjacentAlong R a S T v → ∀ Λ : StrongDual ℝ a, Λ v = 0 → d S Λ = d T Λ) ∧
      (∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, d S Λ = c S Λ) := by
  obtain ⟨r, hr, hb⟩ := (Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ a))).eventually_iff.mp hc
  let b : ContDiffBump (0 : StrongDual ℝ a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hz (Λ : StrongDual ℝ a) (h : Λ ∉ Metric.closedBall 0 r) : b Λ = 0 :=
    b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr h)).le
  refine ⟨fun S Λ => b Λ • c S Λ, ?_, ?_, ?_⟩
  · intro S hS
    apply contDiff_iff_contDiffAt.mpr
    intro Λ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · exact b.contDiffAt.smul ((hb h).1 S hS)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with x hx
    simp only [hz x hx, zero_smul]
  · intro S hS T hT v hv Λ hΛ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · exact congrArg (b Λ • ·) ((hb h).2 S hS T hT v hv hΛ)
    · simp only [hz Λ h, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with Λ hΛ
    intro S _
    simp [show b Λ = 1 from hΛ]

end BanachWeight

open BanachWeight

theorem banachWeight : BanachWeightStatement.{u,v} := by
  intro E _ _ _ R a hR ha F _ _ _ c hc
  obtain ⟨d, hd, hw, he⟩ := cutoff hc
  obtain ⟨f, hf, heq⟩ := smooth_extension hR ha hd hw
  have h : f =ᶠ[𝓝[regular R a] 0] weightedSum R a c := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with Λ hΛ hreg
    rw [heq Λ hreg]
    exact Finset.sum_congr rfl fun S hS => congrArg (_ • ·) (hΛ S hS)
  have ht : Tendsto (weightedSum R a c) (𝓝[regular R a] 0) (𝓝 (f 0)) :=
    (hf.continuous.continuousAt.continuousWithinAt.tendsto).congr' h
  refine ⟨f, hf, h, ht, fun L => ?_⟩
  exact (L.continuous.continuousAt.tendsto.comp ht).congr'
    (Eventually.of_forall (map_weightedSum R a c L))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
