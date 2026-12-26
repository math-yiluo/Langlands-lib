import Langlands.TraceFormula.TwistedDiscrete.RankOneSplitIntegral
import Langlands.TraceFormula.TwistedDiscrete.ArthurProjectionRay
import Langlands.Analysis.ExponentialTailStrip

/-! # From exponential minimal constant terms to pairings of canonical tails -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "R" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "U" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant R
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "ct" => constantTerm F i ν ∅
local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "dY" => rankOneBoundaryMeasure hG hi hν hK
local notation "δ" => rankOneDensity hG hi hν

open Langlands.Analysis

private theorem affine_tail_integral (f : ℝ → ℂ) (s a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Set.Ioi (s + a * b), f x) = b • ∫ t in Set.Ioi a, f (s + b * t) := by
  rw [mul_comm a b, integral_comp_mul_left_Ioi' (fun t => f (s + t)) a hb,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self s (f := (Set.Ioi (s + b * a)).indicator f)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [Set.indicator, Set.mem_Ioi, add_lt_add_iff_left]

private theorem boundary_product_integral {Z : Type} [MeasurableSpace Z] {d : Measure Z}
    {f g : Z → ℂ} {u v : Lp ℂ 2 d} {r s t D₀ : ℝ} (hD : 0 ≤ D₀)
    (hf : ∀ᵐ y ∂d, Real.sqrt D₀ • f y = Real.exp (-r * t) • u y)
    (hg : ∀ᵐ y ∂d, Real.sqrt D₀ • g y = Real.exp (-s * t) • v y) :
    (D₀ : ℂ) * (∫ y, star (f y) * g y ∂d) = Real.exp (-(r + s) * t) • ⟪u, v⟫_ℂ := by
  rw [← Complex.real_smul, MeasureTheory.L2.inner_def, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hy'
  calc
    _ = ⟪Real.sqrt D₀ • f y, Real.sqrt D₀ • g y⟫_ℂ := by
      rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
        Real.mul_self_sqrt hD, RCLike.inner_apply']
      rfl
    _ = _ := by
      rw [hy, hy', inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
        ← Real.exp_add, neg_add, add_mul]

/-- A single exponential for the minimal constant term, after multiplying by the square root
of the modular density. The positive half-line is parametrized by the truncation ray. -/
def HasRankOneBoundaryValue (α : characterLattice T) (T₀ v : V T) (f : A → ℂ)
    (r : ℝ) (b : Lp ℂ 2 dY) : Prop :=
  0 < r ∧ ∀ t : ℝ, 0 < t → ∀ᵐ y ∂dY,
    let x := ω α T₀ + ω α v * t
    Real.sqrt (δ x) • ct f (z x y) = Real.exp (-r * t) • b y

/-- Once the base is sufficiently high, the same boundary normalization works for every
pair of rows and all nonnegative cutoffs on the ray. -/
theorem exists_exponentialTails_of_boundaryValues {α : characterLattice T} (hr : Δ = {α}) :
    ∃ C : ℝ, ∀ T₀ : V T, (∀ β ∈ Δ, C < eval T β T₀) →
      ∀ (v : V T) (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)],
        IsArthurProjectionRay hG hi D hK hρ T₀ v S →
          ∃ k : ℝ, 0 < k ∧ ∀ {I : Type} (e : I → E) (f : I → A → ℂ)
            (r : I → ℝ) (b : I → Lp ℂ 2 dY), (∀ j, LI (f j)) →
            (∀ j, (U (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (f j)) →
            (∀ j, HasRankOneBoundaryValue hG hi hν D hK α T₀ v (f j) (r j) (b j)) →
            HasExponentialTails (fun a j => rayTail S a (e j)) (fun j => k • b j) r := by
  obtain ⟨C, hC⟩ := exists_disjointMinimalCutoff hG hi hν D hK hρ hr
  obtain ⟨c, hc, hI⟩ := exists_rankOneSplitIntegral hG hi hν D hK hρ hr
  refine ⟨C, fun T₀ hT v S _ hS => ?_⟩
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have hω := fullWeight_pos_of_simple_pos hG hi hν D hS.1 hα
  have hk : 0 < c * ω α v := mul_pos hc hω
  refine ⟨Real.sqrt (c * ω α v), Real.sqrt_pos.mpr hk, ?_⟩
  intro I e f r b hf he hb
  refine ⟨fun j => (hb j).1, fun a ha a' ha' j l => ?_⟩
  let u := max a a'
  have hu : 0 ≤ u := ha.trans (le_max_left _ _)
  have hd := hC (truncationAlong T₀ v u) (fun β hβ => by
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact (hT β hβ).trans_le (le_add_of_nonneg_right (mul_nonneg hu (hS.1 β hβ).le)))
  rw [hS.tail_pairing hν ha ha']
  refine (hI _ _ (hS.2.1 u hu).1 hd (e j) (e l) _ _ (hf j) (hf l) (he j) (he l)).trans ?_
  rw [truncationAlong, map_add, map_smul, smul_eq_mul, affine_tail_integral _ _ _ hω,
    ← Complex.real_smul, smul_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hu.trans_lt (Set.mem_Ioi.mp ht)
  have hp := boundary_product_integral (D₀ := δ (ω α T₀ + ω α v * t))
    (f := fun y => ct (f j) (z (ω α T₀ + ω α v * t) y))
    (g := fun y => ct (f l) (z (ω α T₀ + ω α v * t) y))
    (u := b j) (v := b l) (r := r j) (s := r l) (t := t)
    ENNReal.toReal_nonneg ((hb j).2 t ht') ((hb l).2 t ht')
  rw [hp, inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul (Real.sqrt _) (Real.sqrt _),
    Real.mul_self_sqrt hk.le, smul_comm]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
