import Langlands.TraceFormula.Ordinary.Archimedean
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv
import Langlands.Representation.RealReductive.SchwartzCompactApproximation

/-! # Smooth truncations pulled back from a real reductive quotient -/

noncomputable section

open Filter Topology Function NormedSpace
open Langlands.LinearLieGroup Langlands.RealReductive
open Langlands.RealReductive.RealReductiveGroup Langlands.RealReductive.SchwartzCutoff
open scoped ContDiff Manifold ENNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch

universe u v w t

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

open private tendsto_exp_product_pow from
  Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv
open private Profile Profile.diff Profile.bound exists_profile exp_line from
  Langlands.Representation.RealReductive.SchwartzCompactApproximation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)
    {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (S : RealReductiveGroup B Q) {π : G →* Q}

/-- The generator map of a continuous homomorphism is linear, even with a
positive-dimensional kernel. -/
theorem exists_map_exp (hc : Continuous π) :
    ∃ D : R.lieAlgebra →ₗ[ℝ] S.lieAlgebra, ∀ X, π (R.exp X) = S.exp (D X) := by
  have hex (X : R.lieAlgebra) : ∃ Y : S.lieAlgebra, ∀ t : ℝ, π (R.exp (t • X)) = S.exp (t • Y) :=
    S.exists_generator _ (hc.comp (R.continuous_exp.comp (continuous_id.smul continuous_const)))
      (by simp [R.exp_zero]) (fun s t => by rw [R.exp_add_smul, map_mul])
  choose D hD using hex
  have hadd (X Y : R.lieAlgebra) : D (X + Y) = D X + D Y := by
    let : T2Space Q := S.t2Space
    apply S.generator_unique
    intro t
    rw [← hD, smul_add, smul_add]
    have h := (hc.tendsto _).comp (tendsto_exp_product_pow R (t • X) (t • Y))
    simp only [Function.comp_def, map_pow, map_mul, smul_smul, hD] at h
    have h' := tendsto_exp_product_pow S (t • D X) (t • D Y)
    simp only [smul_smul] at h'
    exact tendsto_nhds_unique h h'
  have hsmul (s : ℝ) (X : R.lieAlgebra) : D (s • X) = s • D X := by
    apply S.generator_unique
    intro t
    rw [← hD, smul_smul, hD, smul_smul]
  refine ⟨⟨⟨D, hadd⟩, hsmul⟩, fun X => ?_⟩
  simpa only [one_smul] using! hD X 1

namespace Cutoff

def pair (q : Q) : B × B := (↑(S.toUnits q), ↑(S.toUnits q)⁻¹)

theorem closed_pair : IsClosedEmbedding (pair S) := by
  let e : B × Bᵐᵒᵖ ≃ₜ B × B := (Homeomorph.refl B).prodCongr MulOpposite.opHomeomorph.symm
  exact e.isClosedEmbedding.comp (Units.isClosedEmbedding_embedProduct.comp S.isClosedEmbedding)

def scaled (a : ℝ) (q : Q) : B × B := a • pair S q

theorem exists_scale (n : ℕ) : ∃ a : ℝ, a ≠ 0 ∧
    ∀ q : Q, S.cartanLength q ≤ n → ‖scaled S a q‖ < 1 := by
  obtain ⟨b, hb⟩ := (S.isCompact_cartanLength_sublevel n).bddAbove_image
    (closed_pair S).continuous.norm.continuousOn
  have hp : 0 < |b| + 1 := by positivity
  refine ⟨(|b| + 1)⁻¹, (inv_pos.mpr hp).ne', fun q hq => ?_⟩
  have hbg : ‖pair S q‖ ≤ b := hb ⟨q, hq, rfl⟩
  rw [scaled, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp, mul_one]
  linarith [le_abs_self b]

theorem scaled_left (q : Q) (a : ℝ) (X : S.lieAlgebra) :
    scaled S a (q * S.exp X) =
      ((scaled S a q).1 * exp (X : B), exp (-(X : B)) * (scaled S a q).2) := by
  simp only [scaled, pair, map_mul, S.toUnits_exp, Units.val_mul, mul_inv_rev,
    coe_expUnit, coe_expUnit_inv, Prod.smul_mk, smul_mul_assoc, mul_smul_comm]

theorem scaled_right (q : Q) (a : ℝ) (X : S.lieAlgebra) :
    scaled S a (S.exp X * q) =
      (exp (X : B) * (scaled S a q).1, (scaled S a q).2 * exp (-(X : B))) := by
  simp only [scaled, pair, map_mul, S.toUnits_exp, Units.val_mul, mul_inv_rev,
    coe_expUnit, coe_expUnit_inv, Prod.smul_mk, smul_mul_assoc, mul_smul_comm]

theorem smooth_comp (hc : Continuous π) (a : ℝ) {F : B × B → ℂ} (hF : ContDiff ℝ ∞ F) :
    (fun g => F (scaled S a (π g))) ∈ smooth R := by
  obtain ⟨D, hD⟩ := exists_map_exp R S hc
  intro g
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  simp only [map_mul, hD, scaled_left]
  have he : ContDiff ℝ ∞ (exp : B → B) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x
  have hx := (S.lieAlgebra.toSubmodule.subtypeL.contDiff (n := ∞)).comp
    D.toContinuousLinearMap.contDiff
  exact (hF.comp ((contDiff_const.mul (he.comp hx)).prodMk
    ((he.comp hx.neg).mul contDiff_const))).contDiffAt

variable (π)

/-- A family obtained from one smooth function vanishing on the inner ball and
constant off the outer ball. Invariant derivatives may change the outer constant. -/
def IsError (a : ℕ → ℝ) (e : ℕ → smooth R) : Prop :=
  ∃ F : B × B → ℂ, (ContDiff ℝ ∞ F ∧ (∀ x, ‖x‖ < 1 → F x = 0) ∧
    ∃ c, ∀ x, 2 < ‖x‖ → F x = c) ∧ ∀ n g, (e n).val g = F (scaled S (a n) (π g))

variable {R S π} {a : ℕ → ℝ} {e : ℕ → smooth R}

theorem IsError.bounded (h : IsError R S π a e) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ n g, ‖(e n).val g‖ₑ ≤ M := by
  obtain ⟨F, hF, he⟩ := h
  obtain ⟨M, hM, hb⟩ := Profile.bound (F := F) hF
  exact ⟨M, hM, fun n g => (he n g).symm ▸ hb (scaled S (a n) (π g))⟩

theorem IsError.zero (h : IsError R S π a e) (n : ℕ) (g : G)
    (hg : ‖scaled S (a n) (π g)‖ < 1) : (e n).val g = 0 := by
  obtain ⟨F, hF, he⟩ := h
  exact (he n g).trans (hF.2.1 _ hg)

theorem IsError.invariant (h : IsError R S π a e) (n : ℕ) (z g : G) (hz : π z = 1) :
    (e n).val (z * g) = (e n).val g := by
  obtain ⟨F, _, he⟩ := h
  rw [he, he, map_mul, hz, one_mul]

theorem IsError.left (h : IsError R S π a e) (hc : Continuous π) (X : R.lieAlgebra) :
    IsError R S π a (fun n => left R X (e n)) := by
  obtain ⟨F, hF, he⟩ := h
  obtain ⟨D, hD⟩ := exists_map_exp R S hc
  let Y : B := D X
  let V : B × B → B × B := fun p => (p.1 * Y, (-Y) * p.2)
  have hv : ContDiff ℝ ∞ V := (contDiff_fst.mul contDiff_const).prodMk
    (contDiff_const.mul contDiff_snd)
  refine ⟨_, Profile.diff (F := F) hF hv, fun n g => ?_⟩
  let p := scaled S (a n) (π g)
  have hd := ((exp_line Y).const_mul p.1).prodMk ((exp_line (-Y)).mul_const p.2)
  have hf := (hF.1.differentiable (by simp) p).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hd (by simp)
  change deriv (fun t : ℝ => (e n).val (g * R.exp (t • X))) 0 = _
  simpa only [he, map_mul, hD, map_smul, scaled_left, SetLike.val_smul,
    smul_neg, p, V, Y, Function.comp_def] using hcomp.deriv

theorem IsError.right (h : IsError R S π a e) (hc : Continuous π) (X : R.lieAlgebra) :
    IsError R S π a (fun n => right R X (e n)) := by
  obtain ⟨F, hF, he⟩ := h
  obtain ⟨D, hD⟩ := exists_map_exp R S hc
  let Y : B := D X
  let V : B × B → B × B := fun p => (Y * p.1, p.2 * (-Y))
  have hv : ContDiff ℝ ∞ V := (contDiff_const.mul contDiff_fst).prodMk
    (contDiff_snd.mul contDiff_const)
  refine ⟨_, Profile.diff (F := F) hF hv, fun n g => ?_⟩
  let p := scaled S (a n) (π g)
  have hd := ((exp_line Y).mul_const p.1).prodMk ((exp_line (-Y)).const_mul p.2)
  have hf := (hF.1.differentiable (by simp) p).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt_of_eq 0 hd (by simp)
  change deriv (fun t : ℝ => (e n).val (R.exp (t • X) * g)) 0 = _
  simpa only [he, map_mul, hD, map_smul, scaled_right, SetLike.val_smul,
    smul_neg, p, V, Y, Function.comp_def] using hcomp.deriv

theorem IsError.mixed (h : IsError R S π a e) (hc : Continuous π) (p : Words R) :
    IsError R S π a (fun n => mixed R p (e n)) := by
  obtain ⟨l, r⟩ := p
  induction l with
  | cons X xs ih => exact ih.left hc X
  | nil =>
    induction r with
    | nil => exact h
    | cons X xs ih => exact ih.right hc X

variable (R S)

/-- A sequence of errors for which the complementary cutoff is compact modulo the
kernel. The same scale works for all derivative words. -/
theorem exists_error {Z : Subgroup G} (hc : Continuous π) (ho : IsOpenMap π)
    (hs : Surjective π) (hk : π.ker = Z) :
    ∃ (a : ℕ → ℝ) (e : ℕ → smooth R), IsError R S π a e ∧
      (∀ n : ℕ, ∀ g, S.cartanLength (π g) ≤ n → ‖scaled S (a n) (π g)‖ < 1) ∧
      ∀ n, CompactModulo Z (fun g => 1 - (e n).val g) := by
  choose a ha₀ ha using exists_scale S
  obtain ⟨F, hF, h₁⟩ := exists_profile (B × B)
  let e (n : ℕ) : smooth R := ⟨_, smooth_comp R S hc (a n) hF.1⟩
  refine ⟨a, e, ⟨F, hF, fun _ _ => rfl⟩, fun n g => ha n (π g), fun n => ?_⟩
  let q : Q → G ⧸ Z := fun y => QuotientGroup.mk (surjInv hs y)
  have hq (g : G) : q (π g) = QuotientGroup.mk g := by
    apply QuotientGroup.eq.mpr
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, surjInv_eq hs (π g), inv_mul_cancel]
  have hqc : Continuous q := by
    rw [(ho.isQuotientMap hc hs).continuous_iff, show q ∘ π = QuotientGroup.mk from funext hq]
    exact QuotientGroup.continuous_mk
  have hclosed : IsClosedEmbedding (scaled S (a n)) :=
    (Homeomorph.smulOfNeZero (a n) (ha₀ n)).isClosedEmbedding.comp (closed_pair S)
  refine ⟨_, (hclosed.isCompact_preimage (isCompact_closedBall (0 : B × B) 2)).image hqc,
    fun g hg => ⟨π g, ?_, hq g⟩⟩
  by_contra hx
  have hgt : 2 < ‖scaled S (a n) (π g)‖ := by simpa using hx
  exact hg (sub_eq_zero.mpr (h₁ _ hgt).symm)

end Cutoff

end Langlands.TraceFormula.Ordinary.Arch
