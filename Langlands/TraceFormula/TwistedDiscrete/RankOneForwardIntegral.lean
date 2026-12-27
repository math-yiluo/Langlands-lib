import Langlands.TraceFormula.TwistedDiscrete.SplitDensityIntegrable
import Langlands.TraceFormula.TwistedDiscrete.RankOneHeightCriterion

/-! # Forward square integrability of the minimal constant term in rank one -/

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
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight hG hi ν D Δ
local notation "χ" => chamberCutoff hG hi D hK hρ ∅
local notation "W" => minimalTailProduct hG hi D hK hρ
local notation "ct" => constantTerm F i ν ∅
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "J" => (𝓕).bot
set_option quotPrecheck false in
local notation "M" => (𝓕).M J
local notation "Y" => normOneSubgroup F M × K
set_option quotPrecheck false in
local notation "B" => (𝓕).relativeSimpleRoots J
set_option quotPrecheck false in
local notation "eB" => (𝓕).relativeSplitCoordinatesEquiv J
set_option quotPrecheck false in
local notation "mG" => map F M G ((𝓕).l J ≫ (𝓕).p J)
local notation "hK₀" => isIwasawaCompact_familyBot hG hi hν hK
local notation "z" => rankOneBoundaryPoint hG hi hν (K := K)
local notation "dY" => rankOneBoundaryMeasure hG hi hν hK
local notation "δ" => rankOneDensity hG hi hν
open Langlands.Global.PositiveRealTorus

/-- Normalization of the minimal constant term for Lebesgue measure in the single
coroot coordinate. -/
def rankOneSplitProfile (f : A → ℂ) (y : Y) (t : ℝ) : ℂ :=
  Real.sqrt (δ t) • ct f (z t y)

local notation "p" => rankOneSplitProfile hG hi hν (K := K)

omit [Mono i.hom.hom.left] in
theorem continuous_rankOneBoundaryPoint (y : Y) : Continuous fun t : ℝ => z t y := by
  have h : Continuous fun t : ℝ => (eB).symm (fun _ => t) :=
    (eB).symm.continuous.comp (continuous_pi fun _ => continuous_id)
  unfold rankOneBoundaryPoint StandardParabolicFamily.relativeSplitPoint
  exact ((mG).continuous.comp ((positivePointMap F M ((𝓕).A J) ((𝓕).a J)).continuous.comp
    (continuous_subtype_val.comp h))).mul continuous_const

omit [Mono i.hom.hom.left] in
theorem continuous_rankOneDensity : Continuous (δ) := by
  have he (t : ℝ) : δ t = Real.exp (∑ β : B, t * (𝓕).relativeSplitDensityCoefficient J β) := by
    rw [rankOneDensity, (𝓕).relativeSplitCoordinateDensity_eq, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [funext he]
  fun_prop

omit [Mono i.hom.hom.left] in
theorem continuous_rankOneSplitProfile {f : A → ℂ} (hc : Continuous (ct f)) (y : Y) :
    Continuous (p f y) :=
  (continuous_rankOneDensity hG hi hν).sqrt.smul (hc.comp (continuous_rankOneBoundaryPoint hG hi hν y))

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem mem_boundaryRoot {α : characterLattice T} : α ∈ B ↔ α ∈ Δ := by
  simp only [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, mem_simpleFinset,
    StandardParabolicFamily.bot, Set.notMem_empty, not_false_eq_true, and_true]
  exact Iff.rfl

omit [NumberField F] [Mono i.hom.hom.left] in
private theorem integrable_single_coordinate {α : characterLattice T} (hr : Δ = {α})
    {f : (B → ℝ) → ℂ} (hf : Integrable f) : Integrable fun t : ℝ => f (fun _ => t) := by
  let a : B := ⟨α, (mem_boundaryRoot hG hi hν).mpr (hr.symm ▸ Set.mem_singleton α)⟩
  let ft : Fintype (↥B) := inferInstance
  let : Unique (↥B) := ⟨⟨a⟩, fun b => Subtype.ext (Set.mem_singleton_iff.mp
    (hr ▸ (mem_boundaryRoot hG hi hν).mp b.property))⟩
  have h := (volume_preserving_funUnique (↥B) ℝ).symm _
  rw [show (Unique.fintype : Fintype (↥B)) = ft from Subsingleton.elim _ _] at h
  exact (h.integrable_comp_emb (MeasurableEquiv.funUnique (↥B) ℝ).symm.measurableEmbedding).mpr hf

private theorem memLp_affine {g : ℝ → ℂ} (hc : Continuous g) {w : ℝ → ℂ}
    (hw : Integrable w) {r : ℝ} (he : ∀ t, r < t → ‖w t‖ = ‖g t‖ ^ 2) (a : ℝ)
    {b : ℝ} (hb : 0 < b) : MemLp (fun t => g (a + b * t)) 2 (volume.restrict (Set.Ici 0)) := by
  have hgc : Continuous fun t : ℝ => g (a + b * t) := hc.comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable]
  apply integrableOn_Ici_iff_integrableAtFilter_atTop.mpr
  refine ⟨⟨Set.Ioi ((r - a) / b), Ioi_mem_atTop _, ?_⟩,
    (hgc.norm.pow 2).continuousOn.locallyIntegrableOn measurableSet_Ici⟩
  have hw' : Integrable (fun t : ℝ => ‖w (a + b * t)‖) :=
    ((hw.comp_add_left a).comp_mul_left' hb.ne').norm
  refine hw'.integrableOn.congr_fun (fun t ht => he _ ?_) measurableSet_Ioi
  rw [add_comm, ← sub_lt_iff_lt_add, mul_comm]
  exact (div_lt_iff₀ hb).mp ht

/-- After any positive affine change of the split coordinate, the normalized
constant term is square integrable on the forward ray at almost every boundary
point. The truncation parameter need only give a disjoint cutoff and projection. -/
theorem memLp_rankOneSplitProfile_of_truncation {α : characterLattice T} (hr : Δ = {α})
    {Tp : V T} {S : Submodule ℂ E} [CompleteSpace S]
    (hS : IsCanonicalTruncation hG hi D hK hρ Tp S) (hd : HasDisjointMinimalCutoff hG hi D hK hρ Tp)
    {u : E} {f : A → ℂ} (hf : LI f) (hu : (U u : Q → ℂ) =ᵐ[m] normOneRationalRestriction f)
    (hc : Continuous (ct f)) :
    ∀ᵐ y ∂dY, ∀ a b : ℝ, 0 < b → MemLp (fun t => p f y (a + b * t)) 2
      (volume.restrict (Set.Ici 0)) := by
  have hint := (hS.unfold_tail_pairing hν hr hd hf hf hu hu).1
  obtain ⟨hm, hP, hN⟩ := minimalTailProduct_properties hG hi hν D hK hρ Tp hf hf
  have hN' : ∀ (n : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU J ≫ (𝓕).p J))) (x : A), W Tp f f (n.val * x) = W Tp f f x := by
    have hu' : (𝓕).iU J ≫ (𝓕).p J = Standard.unipotentHom i ν ∅ :=
      Standard.unipotentToParabolic_comp i ν ∅
    rw [hu']
    exact hN
  filter_upwards [integrable_splitDensityProfile (𝓕) J hK₀ hm hP hN' hint] with y hy
  intro a b hb
  refine memLp_affine (continuous_rankOneSplitProfile hG hi hν hc y)
    (integrable_single_coordinate hG hi hν hr hy) (r := ω α Tp) ?_ a hb
  intro t ht'
  change ‖δ t • (star (ct f (z t y) * χ Tp (z t y)) * (ct f (z t y) * χ Tp (z t y)))‖ = _
  have hd' : 0 ≤ δ t := ENNReal.toReal_nonneg
  rw [cutoff_rankOneBoundaryPoint hG hi hν D hK hρ hr, ite_eq_left ht', mul_one,
    norm_smul, Real.norm_of_nonneg hd', norm_mul, norm_star, rankOneSplitProfile,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hd', sq]

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : ProperLevi.InductionData F G}

open Langlands.Stabilization.Spectral
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Analysis
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "S" => FinitePlotSmoothRationalFunctions F G
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {hi : IsMaximalSplitTorus i} {hν : IsGenericCocharacter i ν}
variable
  (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
local notation "Δ" => simpleRelativeRoots i ν
local notation "ω" => ArthurRelative.weight 𝓓.hG hi ν D Δ

/-- The forward half of the rank-one ray bound holds for every represented
eigenrow and every positive direction, with no restriction on the intercept. -/
theorem RepresentsEigenrow.memLp_boundaryProfile {α : characterLattice T} (hr : Δ = {α})
    {X : Fin n → smoothModel F 𝓓.d} {U₀ : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {x : E} {s : ℝ} {f : S}
    (hf : RepresentsEigenrow 𝓓 X U₀ x s f)
    (T₀ : V T) {v : V T} (hv : ∀ β ∈ Δ, 0 < eval T β v) :
    ∀ᵐ y ∂(rankOneBoundaryMeasure 𝓓.hG hi hν hK),
      MemLp (rankOneBoundaryProfile (𝓓 := 𝓓) (hi := hi) (hν := hν) D α T₀ v (evaluate F G f.val) y)
        2 (volume.restrict (Set.Ici 0)) := by
  have hρ := bijective_restrictToTorus_minimal F G T i ν 𝓓.hG hi hν
  obtain ⟨c, hc⟩ := exists_isCanonicalTruncation 𝓓.hG hi hν D hK hρ
  obtain ⟨d, hd⟩ := exists_disjointMinimalCutoff 𝓓.hG hi hν D hK hρ hr
  have hα : α ∈ Δ := hr.symm ▸ Set.mem_singleton α
  let Tp := ((max c d + 1) / eval T α v) • v
  have hTp (β) (hβ : β ∈ Δ) : max c d < eval T β Tp := by
    have he : β = α := Set.mem_singleton_iff.mp (hr ▸ hβ)
    unfold Tp
    rw [he, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hv α hα).ne']
    exact lt_add_one _
  obtain ⟨S₀, hcomp, hS⟩ := hc Tp (fun β hβ => (le_max_left _ _).trans_lt (hTp β hβ))
  have hcut := hd Tp (fun β hβ => (le_max_right _ _).trans_lt (hTp β hβ))
  have hcont : Continuous (constantTerm F i ν ∅ (evaluate F G f.val)) :=
    (hf.constantTerm_automorphic (hi := hi) (hν := hν)).2.1.1
  have h := memLp_rankOneSplitProfile_of_truncation 𝓓.hG hi hν D hK hρ hr hS hcut
    hf.restrict.1 hf.restrict.2 hcont
  filter_upwards [h] with y hy
  exact hy (ω α T₀) (ω α v) (fullWeight_pos_of_simple_pos 𝓓.hG hi hν D hv hα)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
