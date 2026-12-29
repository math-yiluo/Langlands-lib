import Langlands.TraceFormula.TwistedDiscrete.RayBoundaryCount
import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryModes

/-! # Assembling the boundary modes of several parabolics -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {I : Type} [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

/-- The pairing at positive normal distance, with a bound on the rank of the
initial boundary values. The Hilbert space and thresholds are local to one face. -/
def HasBoundaryModePairing (g : ℝ → I → I → ℂ) (s : I → ℝ) (D : ℝ) : Prop :=
  ∃ (J B : Type) (_ : Fintype J) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (b : J → I → B) (q : J → ℝ) (d : J → I → ℝ),
    (∀ j i, 0 < d j i) ∧ (∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j) ∧
    (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0) ∧
    (∀ t : ℝ, 0 < t → ∀ i k, g t i k = ∑ j,
      Real.exp (-(d j i + d j k) * t) • ⟪b j i, b j k⟫_ℂ) ∧
    (Module.finrank ℂ (LinearMap.range (L (fun i => ∑ j, b j i))) : ℝ) ≤ D

open private scaled_mode_inner from Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryModes

/-- Absorb a scalar normalization by scaling all boundary vectors. Only a common
finite-dimensional space containing the coefficients is needed. -/
theorem HasBoundaryModePairing.of_expansion {g : ℝ → I → I → ℂ} {s : I → ℝ} {D : ℝ}
    {J B : Type} [Fintype J] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (b : J → I → B) (q : J → ℝ) (d : J → I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ j i, 0 < d j i) (hq : ∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j)
    (ho : ∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0)
    (hg : ∀ t : ℝ, 0 < t → ∀ i k, g t i k =
      ⟪∑ j, Real.exp (-d j i * t) • b j i, ∑ j, Real.exp (-d j k * t) • b j k⟫_ℂ)
    (W : Submodule ℂ B) [FiniteDimensional ℂ W] (hW : (Module.finrank ℂ W : ℝ) ≤ D)
    (hb : ∀ j i, b j i ∈ W) : HasBoundaryModePairing (fun t i k => c • g t i k) s D := by
  refine ⟨J, B, inferInstance, inferInstance, inferInstance, fun j i => Real.sqrt c • b j i,
    q, d, hd, fun j i h => hq j i (fun hz => h (by simp only [hz, smul_zero])), ?_, ?_, ?_⟩
  · intro j l h i k
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, ho j l h, smul_zero, smul_zero]
  · intro t ht i k
    simp only [hg t ht]
    have h := scaled_mode_inner (fun j => b j i) (fun j => b j k) (fun j => d j i)
      (fun j => d j k) (Real.sqrt c) t (fun j l h => ho j l h i k)
    rwa [Real.mul_self_sqrt hc] at h
  · refine le_trans (Nat.cast_le.mpr (Submodule.finrank_mono ?_)) hW
    rintro _ ⟨x, rfl⟩
    rw [Fintype.linearCombination_apply]
    exact W.sum_mem fun i _ => W.smul_mem _ (W.sum_mem fun j _ =>
      (W.restrictScalars ℝ).smul_mem _ (hb j i))

section Sum

variable {P : Type} [Fintype P] {J B : P → Type} [∀ p, Fintype (J p)]
  [∀ p, NormedAddCommGroup (B p)] [∀ p, InnerProductSpace ℂ (B p)]
  (b : ∀ p, J p → I → B p)

open scoped Classical

private def packed (a : Σ p, J p) (i : I) : PiLp 2 B := PiLp.single 2 a.1 (b a.1 a.2 i)

omit [Fintype I] [∀ p, Fintype (J p)] in
private theorem packed_inner (p : P) (j l : J p) (i k : I) :
    ⟪packed b ⟨p,j⟩ i, packed b ⟨p,l⟩ k⟫_ℂ = ⟪b p j i, b p l k⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single p]
  · simp only [packed, PiLp.single_eq_same]
  · intro r _ hr
    simp only [packed, PiLp.single_eq_of_ne _ hr, inner_zero_left]
  · simp

omit [Fintype I] [∀ p, Fintype (J p)] in
private theorem packed_orthogonal (ho : ∀ p j l, j ≠ l → ∀ i k, ⟪b p j i, b p l k⟫_ℂ = 0)
    (a a' : Σ p, J p) (hne : a ≠ a') (i k : I) : ⟪packed b a i, packed b a' k⟫_ℂ = 0 := by
  obtain ⟨p,j⟩ := a
  obtain ⟨r,l⟩ := a'
  by_cases h : p = r
  · subst r
    rw [packed_inner]
    exact ho p j l (fun he => hne (by rw [he])) i k
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : u = p
  · subst u
    simp only [packed, PiLp.single_eq_of_ne _ h, inner_zero_right]
  simp only [packed, PiLp.single_eq_of_ne _ hu, inner_zero_left]

private theorem packed_rank :
    Module.finrank ℂ (LinearMap.range (L (fun i => ∑ a, packed b a i))) ≤
      ∑ p, Module.finrank ℂ (LinearMap.range (L (fun i => ∑ j, b p j i))) := by
  let W (p : P) := LinearMap.range (L (fun i => ∑ j, b p j i))
  let F : (∀ p, W p) →ₗ[ℂ] PiLp 2 B := {
    toFun := fun x => WithLp.toLp 2 (fun p => (x p).val)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have he (p : P) (i : I) : (∑ a, packed b a i) p = ∑ j, b p j i := by
    rw [Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single p]
    · simp only [WithLp.ofLp_sum, Finset.sum_apply, packed, PiLp.single_eq_same]
    · intro r _ hr
      simp only [WithLp.ofLp_sum, Finset.sum_apply, packed, PiLp.single_eq_of_ne _ hr.symm,
        Finset.sum_const_zero]
    · simp
  have hle : LinearMap.range (L (fun i => ∑ a, packed b a i)) ≤ LinearMap.range F := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun p => ⟨_, ⟨x,rfl⟩⟩, ?_⟩
    ext p
    change L (fun i => ∑ j, b p j i) x = (L (fun i => ∑ a, packed b a i) x) p
    simp only [Fintype.linearCombination_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, he]
  exact (Submodule.finrank_mono hle).trans (F.finrank_range_le.trans_eq (Module.finrank_pi_fintype ℂ))

end Sum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)

/-- Pairings of the faces can have independent Hilbert spaces and independent
cutoff speeds. The sum of their dimension bounds suffices for the joint boundary. -/
theorem HasRayBoundaryData.of_faces {P : Type} [Fintype P]
    {S : ℝ → Submodule ℂ E} [∀ a, CompleteSpace (S a)] {e : I → E} {s : I → ℝ}
    (g : P → ℝ → I → I → ℂ) (v D : P → ℝ) (hv : ∀ p, 0 ≤ v p)
    (hg : ∀ p, HasBoundaryModePairing (g p) s (D p))
    (hpair : ∀ a : ℝ, 0 ≤ a → ∀ i k, ⟪e i, rayTail S a (e k)⟫_ℂ =
      ∑ p, ∫ t in Ioi (v p * a), g p t i k) : HasRayBoundaryData S e s (∑ p, D p) := by
  classical
  unfold HasBoundaryModePairing at hg
  choose J B ft ng ip b q d hd hq ho he hr using hg
  let := ft
  let := ng
  let := ip
  refine ⟨Σ p, J p, PiLp 2 B, inferInstance, inferInstance, inferInstance, packed b,
    fun a => q a.1 a.2, fun a => v a.1, fun a => d a.1 a.2, fun a => hv _,
    fun a => hd _ _, ?_, packed_orthogonal b ho, ?_, ?_⟩
  · rintro ⟨p,j⟩ i hn
    exact hq p j i (fun hz => hn ((PiLp.single_eq_zero_iff 2 p).mpr hz))
  · intro a ha i k
    rw [hpair a ha, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [packed_inner]
    rw [← integral_finsetSum _ (fun j _ => (integrableOn_exp_mul_Ioi
      (neg_lt_zero.mpr (add_pos (hd p j i) (hd p j k))) (v p * a)).smul_const _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact he p t ((mul_nonneg (hv p) ha).trans_lt (mem_Ioi.mp ht)) i k
  · refine (Nat.cast_le.mpr (packed_rank b)).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun p _ => hr p

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
