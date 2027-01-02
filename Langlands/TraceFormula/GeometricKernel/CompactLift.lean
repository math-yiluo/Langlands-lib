import Langlands.TraceFormula.GeometricKernel.SmoothLift
import Langlands.TraceFormula.GeometricKernel.Evaluation
import Langlands.TraceFormula.CanonicalCompactTwistedTraceExpansion
import Langlands.TraceFormula.TwistedDiscrete.TranslatedRestriction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Compact smooth tests in the norm-one chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre PositiveRealTorus
  InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "π₁" => RestrictionSplitCentre.canonicalNormOneProjection hG
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G

/-- The kernel average on a norm-one argument uses the intrinsic positive Haar
measure of the canonical norm-one test. -/
theorem average_eq_canonicalNormOneAverage (f : A → ℂ) (x : H) :
    average hG f x.val = canonicalNormOneAverage F G hG f x := by
  exact ((measurePreserving_positiveCentreEquiv F G hG).integral_comp
    (positiveCentreEquiv F G hG).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z => f (z.val * x.val))).symm

theorem average_eq_comp_projection (f : A → ℂ) :
    average hG f = canonicalNormOneAverage F G hG f ∘ (π₁) := by
  rw [average_eq_pullback]
  exact funext fun x => average_eq_canonicalNormOneAverage hG f (π₁ x)

/-- Lift a function on the norm-one group using the fixed smooth, mass-one
weight in the positive central coordinates. -/
def compactLift : ((H) → ℂ) →ₗ[ℂ] ((A) → ℂ) where
  toFun f x := smoothWeight hG (centreCoordinates hG x).1 * f (π₁ x)
  map_add' f g := funext fun x => mul_add _ _ _
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul]
    exact mul_left_comm _ _ _

theorem compactLift_restrict (g : A → ℂ) :
    compactLift hG (fun x => g x.val) = fibreLift hG (smoothWeight hG) g := rfl

theorem average_compactLift (f : H → ℂ) : average hG (compactLift hG f) = f ∘ (π₁) := by
  have he : compactLift hG f = fibreLift hG (smoothWeight hG) (f ∘ (π₁)) := by
    funext x
    simp only [compactLift,LinearMap.coe_mk,AddHom.coe_mk,fibreLift,normOnePullback,
      Function.comp_apply,canonicalNormOneProjection_coe]
  rw [he,average_fibreLift hG (integral_smoothWeight hG)]
  funext x
  simp only [normOnePullback,Function.comp_apply,canonicalNormOneProjection_coe]

theorem canonicalNormOneAverage_compactLift (f : H → ℂ) :
    canonicalNormOneAverage F G hG (compactLift hG f) = f := by
  funext x
  rw [← average_eq_canonicalNormOneAverage,average_compactLift,Function.comp_apply,
    canonicalNormOneProjection_coe]

theorem exists_support_compactLift {Ω : Set (H)} (hΩ : IsCompact Ω) :
    ∃ C : Set (A), IsCompact C ∧ ∀ f : H → ℂ, Function.support f ⊆ Ω →
      Function.support (compactLift hG f) ⊆ C := by
  refine ⟨_,((hasCompactSupport_smoothWeight hG).prod hΩ).image
    (centreCoordinates hG).symm.continuous,?_⟩
  intro f hf x hx
  change smoothWeight hG (centreCoordinates hG x).1 * f (π₁ x) ≠ 0 at hx
  obtain ⟨hz,hn⟩ := mul_ne_zero_iff.mp hx
  exact ⟨centreCoordinates hG x,⟨subset_tsupport _ hz,hf hn⟩,(centreCoordinates hG).symm_apply_apply x⟩

/-- Compact support converts a left finite level into a right finite level. -/
theorem isTest_of_finite_left {g : A → ℂ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : ∀ y : B, functionInfiniteSlice F G g y ∈ InfinitePlotSmoothFunctions F G)
    {K : Subgroup (B)} (hK : IsOpen (K : Set (B)))
    (hl : ∀ k ∈ K, ∀ x : A, g (ofFinite F G k * x) = g x) : IsAdelicTestFunction F G g := by
  let u := fun _ : Unit => fun x : A => g x⁻¹
  have hi : HasCompactSupport (u ()) := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.image continuous_inv) ?_
    exact fun x hx => ⟨x⁻¹,subset_tsupport g hx,inv_inv x⟩
  have hu (i : Unit) (k : B) (hk : k ∈ K) (x : A) : u i (x * ofFinite F G k) = u i x := by
    simp only [u,mul_inv_rev,← map_inv,hl _ (K.inv_mem hk)]
  obtain ⟨V,_,hv⟩ := TwistedDiscrete.NormalizedDiscrete.exists_common_left_level u hi
    (fun _ => Set.Subset.rfl) hK hu
  refine ⟨⟨hg,hs,V.toSubgroup,V.isOpen,?_⟩,hc,K,hK,hl⟩
  intro k hk x
  simpa only [u,mul_inv_rev,map_inv,inv_inv] using hv () k⁻¹ (V.inv_mem hk) x⁻¹

theorem finite_projection (g : A) : finite F G (π₁ g).val = finite F G g := by
  obtain ⟨d,hs⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨_,_,he⟩ := canonicalProjection_pair hG hs (finite F G g)
  have h := he (infinite F G g)
  rw [pair_projections] at h
  rw [h,finite_pair]

variable {f : (normOneSubgroup F G) → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
  (hs : ∀ y : FiniteAdelicGroupPoints F G,
    functionInfiniteSlice F G (f ∘ RestrictionSplitCentre.canonicalNormOneProjection hG) y ∈
      InfinitePlotSmoothFunctions F G)
  {K : Subgroup (FiniteAdelicGroupPoints F G)}
  (hK : IsOpen (K : Set (FiniteAdelicGroupPoints F G)))
  (hl : ∀ k ∈ K, ∀ x : normOneSubgroup F G,
    f (RestrictionSplitCentre.canonicalNormOneProjection hG (ofFinite F G k) * x) = f x)

include hf hc hs hK hl

set_option maxHeartbeats 1300000 in
/-- Smooth compactly supported functions in the norm-one chart with a left
finite level are restrictions of two-sided adelic tests. -/
theorem exists_restrict_test : ∃ g : tests F G, ∀ x : H, g.val x.val = f x := by
  obtain ⟨d,hsmooth⟩ := hG.exists_smoothOfRelativeDimension
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  have harch := hc.image ((infinite F G).continuous.comp continuous_subtype_val)
  obtain ⟨C,hC,hsub⟩ := exists_compact_superset harch
  obtain ⟨b,hb,hb₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    harch.isClosed hsub
  let g := fun x : A => (b (infinite F G x) : ℂ) * f (π₁ x)
  have hg : Continuous g := (Complex.continuous_ofReal.comp
    (b.contMDiff.continuous.comp (infinite F G).continuous)).mul
      (hf.comp (centreCoordinates hG).continuous.snd)
  have hcg : HasCompactSupport g := by
    have hfin := hc.image ((finite F G).continuous.comp continuous_subtype_val)
    refine HasCompactSupport.of_support_subset_isCompact
      ((hC.prod hfin).image (continuous_pair F G)) ?_
    intro x hx
    change (b (infinite F G x) : ℂ) * f (π₁ x) ≠ 0 at hx
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
    refine ⟨(infinite F G x,finite F G x),⟨?_,π₁ x,subset_tsupport _ h₂,finite_projection hG x⟩,
      pair_projections F G x⟩
    by_contra ho
    exact h₁ (by rw [hb₀ _ ho,Complex.ofReal_zero])
  have hl' (k : B) (hk : k ∈ K) (x : A) : g (ofFinite F G k * x) = g x := by
    simp only [g,map_mul,infinite_ofFinite,one_mul,hl k hk]
  have hs' (y : B) : functionInfiniteSlice F G g y ∈ InfinitePlotSmoothFunctions F G := by
    apply (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
    have hy := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hs y)
    have hprod := contDiff_mul.contMDiff.comp
      ((Complex.ofRealCLM.contMDiff.comp b.contMDiff).prodMk_space hy)
    apply hprod.congr
    intro x
    simp only [Function.comp_apply,functionInfiniteSlice,g,infinite_pair]
    rfl
  refine ⟨⟨g,isTest_of_finite_left hg hcg hs' hK hl'⟩,?_⟩
  intro x
  change (b (infinite F G x.val) : ℂ) * f (π₁ x.val) = f x
  rw [canonicalNormOneProjection_coe]
  by_cases hx : f x = 0
  · rw [hx,mul_zero]
  have h1 : b (infinite F G x.val) = 1 := hb.self_of_nhdsSet _ ⟨x,subset_tsupport _ hx,rfl⟩
  rw [h1,Complex.ofReal_one,one_mul]

theorem compactLift_isTest : IsAdelicTestFunction F G (compactLift hG f) := by
  obtain ⟨g,hg⟩ := exists_restrict_test hG hf hc hs hK hl
  rw [← show (fun x : H => g.val x.val) = f from funext hg,compactLift_restrict]
  exact fibreLift_isTest hG g.property

end Langlands.TraceFormula.GeometricKernel.Adelic
