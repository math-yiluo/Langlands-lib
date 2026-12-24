import Langlands.TraceFormula.TwistedDiscrete.TruncationNesting
import Langlands.TraceFormula.TwistedDiscrete.EigenrowDisplacement
import Langlands.Global.AdelicSmoothIwasawaHeight
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction
import Langlands.Global.ArthurTruncationRay

/-! # Linear control of the Arthur cutoff along a smooth flow -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open scoped Manifold ContDiff
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.ArthurTruncation.Idempotence

section Uniform

variable {Y W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Group Y] [TopologicalSpace Y] [ChartedSpace W Y] [LieGroup 𝓘(ℝ, W) ∞ Y]

local notation "IY" => 𝓘(ℝ, W)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IC" => 𝓘(ℝ, ℂ)

private theorem uniform_conjugate (f : Y → ℂ) (hf : ContMDiff IY IC ∞ f) (hf₀ : f 1 = 0)
    (c : ℝ → Y) (hc : ContMDiff IR IY ∞ c) (hc₀ : c 0 = 1) {B : Set Y} (hB : IsCompact B) :
    ∃ C : ℝ, ∀ k ∈ B, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f (k * c t * k⁻¹)‖ ≤ C * |t| := by
  let F (p : Y × ℝ) (t : ℝ) := f (p.1 * c t * p.1⁻¹)
  have hs : ContMDiff ((ModelWithCorners.prod IY IR).prod IR) IC ∞ (Function.uncurry F) :=
    hf.comp (((contMDiff_fst.comp contMDiff_fst).mul (hc.comp contMDiff_snd)).mul
      (contMDiff_fst.comp contMDiff_fst).inv)
  let L := fun p : Y × ℝ => fderiv ℝ (F p) p.2
  have hL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp := (hs (p, p.2)).mfderiv F Prod.snd
      (contMDiffAt_snd : ContMDiffAt (ModelWithCorners.prod IY IR) IR ∞ Prod.snd p) (m := ∞) (by simp)
    have heq : inTangentCoordinates IR IC Prod.snd (fun z => F z z.2)
        (fun z => mfderiv IR IC (F z) z.2) p = L := by
      funext q
      rw [inTangentCoordinates_eq _ _ _ (by simp) (by simp)]
      simp only [tangentBundleCore_coordChange_model_space, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]
      rw [mfderiv_eq_fderiv]
      rfl
    rw [heq] at hp
    exact hp.continuousAt
  obtain ⟨C, hC⟩ := ((hB.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hL.norm).bddAbove
  refine ⟨C, fun k hk t ht => ?_⟩
  have hs' : ContMDiff IR IC ∞ (F (k, t)) :=
    hf.comp ((contMDiff_const.mul hc).mul contMDiff_const)
  have hd := (contMDiff_iff_contDiff.mp hs').differentiable (by simp)
  have hb (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : ‖fderiv ℝ (F (k, t)) u‖ ≤ C :=
    hC ⟨(k, u), ⟨hk, hu⟩, rfl⟩
  have he := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (fun u _ => hd u)
    hb (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ht
  simpa only [F, hc₀, mul_one, mul_inv_cancel, hf₀, sub_zero, Real.norm_eq_abs] using he

end Uniform

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
variable {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hmax : IsMaximalCompactSubgroup F G K)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "ι" => ofInfinite F G
local notation "Δ" => simpleRelativeRoots i ν
local notation "ht" => height hi hK hρ
local notation "pr" => canonicalNormOneProjection hG
local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "ω" => ArthurRelative.weight hG hi ν D Δ

include hν hmax in
/-- In each fundamental weight the Iwasawa height changes at most linearly
along a projected directional flow, uniformly in the adelic base point. -/
theorem exists_weight_height_displacement (β : Δ) {X : smoothModel F d} {c : ℝ → M}
    (hc : DirectionalFlow hs X c) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x : A,
      |ω β.val (ht x - ht (x * (pr (ι (c t))).val))| ≤ C * |t| := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨m, hm⟩ := hρ.surjective (fundamentalWeight hG hi hν D β)
  let w := realParameterPairing F P₀ m
  have hw (x : A) : ω β.val (ht x) = w (hK.height x) := by
    rw [← pair_fundamentalWeight hG hi hν D β, ← hm, height, pair_toA0]
  let f (y : M) := (w (hK.height (ι y)) : ℂ)
  have hf : ContMDiff I∞ 𝓘(ℝ, ℂ) ∞ f := by
    have h := hK.hasSmoothHeightPairings_of_maximalCompact hs hmax (realToComplexParameter P₀ m) 1
    simp only [complexParameterPairing_realToComplex] at h
    exact h
  have hf₀ : f 1 = 0 := by simp only [f, map_one, hK.height_of_mem K.one_mem, map_zero, Complex.ofReal_zero]
  let a := normOneInf hG ∘ c
  have ha := hc.project hG
  obtain ⟨C, hC⟩ := uniform_conjugate f hf hf₀ a ha.1 ha.2.1
    (hK.isCompact.image (infinite F G).continuous)
  refine ⟨C, fun t ht' x => ?_⟩
  have he : (pr (ι (c t))).val = ι (a t) := (normOneInf_smooth hs hG).2 (c t)
  obtain ⟨k, hk, hkx⟩ := hK.exists_height_mul_eq_add x (ι (a t))
  let u := infinite F G k
  have hconj : k * ι (a t) = ι (u * a t * u⁻¹) * k := by
    obtain ⟨ki, kf, hk'⟩ : ∃ ki kf, k = pair F G ki kf := ⟨_, _, (pair_projections F G k).symm⟩
    simp only [u, hk', infinite_pair, ofInfinite_eq_pair, pair_mul]
    congr 1 <;> group
  rw [he, map_sub, hw, hw, hkx, hconj, hK.height_mul_right _ hk, map_add,
    sub_add_cancel_left, abs_neg]
  simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hC u ⟨k, hk, rfl⟩ t ht'

/-- The truncation parameter at signed displacement `a` on the line through `T₁` in direction `v`. -/
def truncationAlong (T₁ v : V T) (a : ℝ) : V T := T₁ + a • v

include hν hmax in
/-- The same linear shift works for every base parameter and adelic point. -/
theorem exists_linear_truncationShift {v : V T} (hv : ∀ β ∈ Δ, 0 < eval T β v)
    {X : smoothModel F d} {c : ℝ → M} (hc : DirectionalFlow hs X c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ T₁ : V T,
      HasTruncationShift hG hi D hK hρ T₁ (truncationAlong T₁ v (B * |t|)) (pr (ι (c t))) := by
  let : Fintype Δ := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  choose C hC using fun β : Δ => exists_weight_height_displacement hG hi hν D hK hρ hs hmax β hc
  obtain ⟨B, hB⟩ := (Set.finite_range (fun β : Δ => C β / ω β.val v)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun t ht' T₁ β hβ x => ?_⟩
  have hp := fullWeight_pos_of_simple_pos hG hi hν D hv hβ
  have hle : C ⟨β, hβ⟩ ≤ max B 0 * ω β v :=
    (div_le_iff₀ hp).mp ((hB ⟨⟨β, hβ⟩, rfl⟩).trans (le_max_left _ _))
  rw [truncationAlong, add_sub_cancel_left, map_smul, smul_eq_mul, mul_right_comm]
  exact (le_abs_self _).trans ((hC ⟨β, hβ⟩ t ht' x).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg t)))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
