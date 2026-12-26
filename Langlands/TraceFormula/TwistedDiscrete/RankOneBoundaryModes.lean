import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues
import Langlands.TraceFormula.TwistedDiscrete.ThresholdTruncationCount

/-! # Pairing finite families of orthogonal modes in rank one -/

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

open private affine_tail_integral from
  Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues

private theorem mode_product_integral {Z : Type} [MeasurableSpace Z] {d : Measure Z}
    {f g : Z → ℂ} {u v : Lp ℂ 2 d} {D₀ : ℝ} (hD : 0 ≤ D₀)
    (hf : ∀ᵐ y ∂d, Real.sqrt D₀ • f y = u y)
    (hg : ∀ᵐ y ∂d, Real.sqrt D₀ • g y = v y) :
    (D₀ : ℂ) * (∫ y, star (f y) * g y ∂d) = ⟪u, v⟫_ℂ := by
  rw [← Complex.real_smul, MeasureTheory.L2.inner_def, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hy'
  rw [← hy, ← hy', inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
    Real.mul_self_sqrt hD, RCLike.inner_apply']
  rfl

private theorem scaled_mode_inner {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {J : Type} [Fintype J] (b b' : J → B) (d d' : J → ℝ) (k t : ℝ)
    (ho : ∀ j l, j ≠ l → ⟪b j, b' l⟫_ℂ = 0) :
    (k * k) • ⟪∑ j, Real.exp (-d j * t) • b j, ∑ j, Real.exp (-d' j * t) • b' j⟫_ℂ =
      ∑ j, Real.exp (-(d j + d' j) * t) • ⟪k • b j, k • b' j⟫_ℂ := by
  classical
  rw [inner_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul (Real.exp _),
      ← Real.exp_add, inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul k k,
      neg_add, add_mul, smul_comm]
  · intro l _ hlj
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, ho l j hlj, smul_zero, smul_zero]
  · simp

/-- The normalized minimal constant term on a ray as a finite sum in boundary `L²`.
Each component has its own positive decay rate. -/
def HasRankOneBoundaryModes (α : characterLattice T) (T₀ v : V T) (f : A → ℂ)
    {J : Type} [Fintype J] (d : J → ℝ) (b : J → Lp ℂ 2 dY) : Prop :=
  (∀ j, 0 < d j) ∧ ∀ t : ℝ, 0 < t → ∀ᵐ y ∂dY,
    let x := ω α T₀ + ω α v * t
    Real.sqrt (δ x) • ct f (z x y) = (∑ j, Real.exp (-d j * t) • b j : Lp ℂ 2 dY) y

/-- One normalization works simultaneously for all finite threshold families on a
sufficiently high projection ray. -/
theorem exists_thresholdExpansion_of_boundaryModes {α : characterLattice T} (hr : Δ = {α}) :
    ∃ C : ℝ, ∀ T₀ : V T, (∀ β ∈ Δ, C < eval T β T₀) →
      ∀ (v : V T) (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)],
        IsArthurProjectionRay hG hi D hK hρ T₀ v S →
          ∃ k : ℝ, 0 < k ∧ ∀ {I J : Type} [Fintype J] (e : I → E) (f : I → A → ℂ)
            (s : I → ℝ) (q : J → ℝ) (d : J → I → ℝ) (b : J → I → Lp ℂ 2 dY),
            (∀ i, LI (f i)) → (∀ i, (U (e i) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (f i)) →
            (∀ i, HasRankOneBoundaryModes hG hi hν D hK α T₀ v (f i) (fun j => d j i)
              (fun j => b j i)) → (∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j) →
            (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0) →
            HasThresholdExpansion (fun a i => rayTail S a (e i)) (fun j i => k • b j i) s q d := by
  obtain ⟨C, hC⟩ := exists_disjointMinimalCutoff hG hi hν D hK hρ hr
  obtain ⟨c, hc, hI⟩ := exists_rankOneSplitIntegral hG hi hν D hK hρ hr
  refine ⟨C, fun T₀ hT v S _ hS => ?_⟩
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have hω := fullWeight_pos_of_simple_pos hG hi hν D hS.1 hα
  have hk : 0 < c * ω α v := mul_pos hc hω
  refine ⟨Real.sqrt (c * ω α v), Real.sqrt_pos.mpr hk, ?_⟩
  intro I J _ e f s q d b hf he hb hq ho
  refine ⟨fun j i => (hb i).1 j, fun j i hij => hq j i (fun h => hij (by simp only [h, smul_zero])),
    ?_, fun a ha a' ha' j l => ?_⟩
  · intro j l hjl i k
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, ho j l hjl, smul_zero, smul_zero]
  let u := max a a'
  have hu : 0 ≤ u := ha.trans (le_max_left _ _)
  have hd := hC (truncationAlong T₀ v u) (fun β hβ => by
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact (hT β hβ).trans_le (le_add_of_nonneg_right (mul_nonneg hu (hS.1 β hβ).le)))
  rw [hS.tail_pairing hν ha ha']
  refine (hI _ _ (hS.2.1 u hu).1 hd (e j) (e l) _ _ (hf j) (hf l) (he j) (he l)).trans ?_
  rw [truncationAlong, map_add, map_smul, smul_eq_mul, affine_tail_integral _ _ _ hω,
    ← Complex.real_smul, smul_smul, ← integral_smul]
  rw [← integral_finsetSum _ (fun p _ => (integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr (add_pos ((hb j).1 p) ((hb l).1 p))) u).smul_const _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := hu.trans_lt (Set.mem_Ioi.mp ht)
  have hp := mode_product_integral (D₀ := δ (ω α T₀ + ω α v * t))
    (f := fun y => ct (f j) (z (ω α T₀ + ω α v * t) y))
    (g := fun y => ct (f l) (z (ω α T₀ + ω α v * t) y))
    (u := ∑ p, Real.exp (-d p j * t) • b p j) (v := ∑ p, Real.exp (-d p l * t) • b p l)
    ENNReal.toReal_nonneg ((hb j).2 t ht') ((hb l).2 t ht')
  rw [hp]
  conv_lhs => rw [← Real.mul_self_sqrt hk.le]
  exact scaled_mode_inner (fun p => b p j) (fun p => b p l) (fun p => d p j) (fun p => d p l)
    _ t (fun p r hpr => ho p r hpr j l)

variable {hG hi hν D hK} {α : characterLattice T}

/-- Moving the starting point along the ray rescales the modes separately. -/
theorem HasRankOneBoundaryModes.shift {T₀ v : V T} {f : A → ℂ}
    {J : Type} [Fintype J] {d : J → ℝ} {b : J → Lp ℂ 2 dY}
    (h : HasRankOneBoundaryModes hG hi hν D hK α T₀ v f d b) {a : ℝ} (ha : 0 ≤ a) :
    HasRankOneBoundaryModes hG hi hν D hK α (truncationAlong T₀ v a) v f d
      (fun j => Real.exp (-d j * a) • b j) := by
  refine ⟨h.1, fun t ht => ?_⟩
  have he : ∑ j, Real.exp (-d j * (a + t)) • b j =
      ∑ j, Real.exp (-d j * t) • Real.exp (-d j * a) • b j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← Real.exp_add, mul_add, add_comm]
  filter_upwards [h.2 (a + t) (add_pos_of_nonneg_of_pos ha ht)] with y hy
  dsimp only [truncationAlong] at hy ⊢
  rw [map_add, map_smul, smul_eq_mul, mul_comm a, add_assoc, ← mul_add, hy, he]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
