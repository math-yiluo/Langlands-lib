import Langlands.TraceFormula.TwistedDiscrete.RankOneSplitIntegral
import Langlands.TraceFormula.TwistedDiscrete.GrowingRay
import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues

/-! # Normalized constant terms for growing modes on a rank-one ray -/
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

open private affine_tail_integral from
  Langlands.TraceFormula.TwistedDiscrete.RankOneBoundaryValues

private theorem profile_product_integral {Z : Type} [MeasurableSpace Z] {d : Measure Z}
    {f g : Z → ℂ} {u v : Lp ℂ 2 d} {k D₀ : ℝ} (hD : 0 ≤ D₀)
    (hf : ∀ᵐ y ∂d, k • Real.sqrt D₀ • f y = u y)
    (hg : ∀ᵐ y ∂d, k • Real.sqrt D₀ • g y = v y) :
    (k * k) • ((D₀ : ℂ) * (∫ y, star (f y) * g y ∂d)) = ⟪u, v⟫_ℂ := by
  rw [← Complex.real_smul, MeasureTheory.L2.inner_def, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hf, hg] with y hy hy'
  rw [← hy, ← hy', inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    ← mul_smul k k, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    ← mul_smul (Real.sqrt D₀) (Real.sqrt D₀), Real.mul_self_sqrt hD, RCLike.inner_apply']
  rfl

private theorem cutoff_integral {a : ℝ} (ha : a ≤ 2) {f : ℝ → ℂ}
    (hf : ∀ u, 2 < u → f u = 0) :
    (∫ u in Set.Ioi a, f u) = ∫ u in a..2, f u := by
  rw [intervalIntegral.integral_of_le ha, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  by_cases hu : u ≤ 2
  · simp [Set.indicator, hu]
  · simp [Set.indicator, hf u (lt_of_not_ge hu)]

/-- A representative of an ambient vector whose minimal constant term gives
`p` on the positive ray after normalization by the density and a common
measure factor `k`. -/
def HasRankOneRayProfile (α : characterLattice T) (T₀ v : V T) (k : ℝ) (e : E)
    (p : ℝ → Lp ℂ 2 dY) : Prop :=
  ∃ f : A → ℂ, LI f ∧ (U e : Q → ℂ) =ᵐ[m] normOneRationalRestriction f ∧
    ∀ u : ℝ, 0 < u → ∀ᵐ y ∂dY,
      let x := ω α T₀ + ω α v * u
      k • Real.sqrt (δ x) • ct f (z x y) = p u y

/-- The same normalization works for all profiles on a fixed sufficiently
high ray. Only the second profile has to vanish above two. -/
theorem exists_rankOneRayProfilePairing {α : characterLattice T} (hr : Δ = {α}) :
    ∃ C : ℝ, ∀ T₀ : V T, (∀ β ∈ Δ, C < eval T β T₀) →
      ∀ (v : V T) (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)],
        IsArthurProjectionRay hG hi D hK hρ T₀ v S →
          ∃ k : ℝ, 0 < k ∧ ∀ a ∈ Set.Icc (0 : ℝ) 2, ∀ (e e' : E) (p p' : ℝ → Lp ℂ 2 dY),
            HasRankOneRayProfile hG hi hν D hK α T₀ v k e p →
            HasRankOneRayProfile hG hi hν D hK α T₀ v k e' p' → (∀ u, 2 < u → p' u = 0) →
            ⟪rayTail S a e, rayTail S a e'⟫_ℂ = ∫ u in a..2, ⟪p u, p' u⟫_ℂ := by
  obtain ⟨C, hC⟩ := exists_disjointMinimalCutoff hG hi hν D hK hρ hr
  obtain ⟨c, hc, hI⟩ := exists_rankOneSplitIntegral hG hi hν D hK hρ hr
  refine ⟨C, fun T₀ hT v S _ hS => ?_⟩
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  have hω := fullWeight_pos_of_simple_pos hG hi hν D hS.1 hα
  have hk : 0 < c * ω α v := mul_pos hc hω
  refine ⟨Real.sqrt (c * ω α v), Real.sqrt_pos.mpr hk, ?_⟩
  rintro a ha e e' p p' ⟨f, hf, he, hp⟩ ⟨g, hg, he', hp'⟩ hv
  have hd := hC (truncationAlong T₀ v a) (fun β hβ => by
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact (hT β hβ).trans_le (le_add_of_nonneg_right (mul_nonneg ha.1 (hS.1 β hβ).le)))
  refine (hI _ _ (hS.2.1 a ha.1).1 hd e e' f g hf hg he he').trans ?_
  rw [truncationAlong, map_add, map_smul, smul_eq_mul, affine_tail_integral _ _ _ hω,
    ← Complex.real_smul, smul_smul, ← integral_smul,
    ← cutoff_integral ha.2 (f := fun u => ⟪p u, p' u⟫_ℂ) (fun u hu => by rw [hv u hu, inner_zero_right])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' := ha.1.trans_lt (Set.mem_Ioi.mp hu)
  have hprod := profile_product_integral (D₀ := δ (ω α T₀ + ω α v * u))
    (f := fun y => ct f (z (ω α T₀ + ω α v * u) y))
    (g := fun y => ct g (z (ω α T₀ + ω α v * u) y))
    (u := p u) (v := p' u) (k := Real.sqrt (c * ω α v))
    ENNReal.toReal_nonneg (hp u hu') (hp' u hu')
  rw [Real.mul_self_sqrt hk.le] at hprod
  exact hprod

/-- Paired profiles of the smooth extension and its weak image imply the
equal-cutoff identities used for growing-mode counting. -/
theorem exists_growingRayPairing {α : characterLattice T} (hr : Δ = {α}) :
    ∃ C : ℝ, ∀ T₀ : V T, (∀ β ∈ Δ, C < eval T β T₀) →
      ∀ (v : V T) (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)],
        IsArthurProjectionRay hG hi D hK hρ T₀ v S →
          ∃ k : ℝ, 0 < k ∧ ∀ {I : Type*} (e w : I → E) (b : I → Lp ℂ 2 dY) (t : I → ℂ) (q : ℝ),
            (∀ j, HasRankOneRayProfile hG hi hν D hK α T₀ v k (e j) (radialCutoff (t j) (b j))) →
            (∀ j, HasRankOneRayProfile hG hi hν D hK α T₀ v k (w j)
              (radialImage q (radialCutoff (t j) (b j)))) →
            HasGrowingRayPairing S e w b t q := by
  obtain ⟨C, hC⟩ := exists_rankOneRayProfilePairing hG hi hν D hK hρ hr
  refine ⟨C, fun T₀ hT v S _ hS => ?_⟩
  obtain ⟨k, hk, h⟩ := hC T₀ hT v S hS
  refine ⟨k, hk, ?_⟩
  intro I e w b t q he hw
  exact ⟨fun a ha j l => h a ha _ _ _ _ (he j) (he l) (fun _ hu => radialCutoff.vanish _ _ hu.le),
    fun j l => h 0 ⟨le_rfl, by norm_num⟩ _ _ _ _ (hw j) (he l)
      (fun _ hu => radialCutoff.vanish _ _ hu.le)⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
