import Langlands.TraceFormula.TwistedDiscrete.InducedCompactPicture
import Langlands.TraceFormula.TwistedDiscrete.ParabolicTestKernel

/-! # Convolution of normalized Levi sections in Iwasawa coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.Global.RestrictionSplitCentre
open Langlands.Global.AdelicGroupPoints.ParabolicIwasawaMeasure
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "rad" => SubgroupFunctor.range (X.iU ≫ X.p)
local notation "N" => AdelicSubgroupPoints.adelicPoints F G rad
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G rad
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "Disc" => discreteSpectrum F M red
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)

attribute [local instance] radical_closed radical_lc compact_K second_K

local notation "dg" => (Measure.haar : Measure A)
local notation "j" => (fun m => map F X.P G X.p (map F M X.P X.l m))
open InducedInnerProductIntegrable

/-- Radical-first Iwasawa integration of an integrable continuous Banach-valued
function, with the density included in the integrand. -/
theorem integral_iwasawa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : A → E} (hc : Continuous g) (hi : Integrable g dg) :
    (∫ x, g x ∂dg) = ∫ k : D.K, ∫ u : N, ∫ m : B,
      inverseModulus X.l m • g (u.val * j m * k.val) ∂X.μM ∂dn ∂dk := by
  let := X.hMul
  let δ := fun m : B => ENNReal.ofReal (inverseModulus X.l m)
  have hd : Measurable δ := ENNReal.measurable_ofReal.comp (continuous_inverseModulus X.l).measurable
  let ν := X.μM.withDensity δ
  let : SFinite ν := inferInstanceAs (SFinite (Measure.withDensity X.μM δ))
  let : SFinite dn := inferInstanceAs (SFinite (AdelicSubgroupPoints.quotientMassNormalizer F G rad •
    (Measure.haar : Measure N)))
  let p : (N × B) × D.K → A := fun z => z.1.1.val * j z.1.2 * z.2.val
  have hp : Continuous p := by
    have hj : Continuous j := (map F X.P G X.p).continuous.comp (map F M X.P X.l).continuous
    exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (hj.comp (continuous_snd.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd)
  have hm : MeasurePreserving p (((dn).prod ν).prod dk) dg :=
    ⟨hp.measurable, map_iwasawaProduct X.p X.iU X.l X.hUR X.μM X.hK.isCompact X.hμM⟩
  have ht := hm.integrable_comp_of_integrable hi
  rw [← hm.map_eq, integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable]
  refine (integral_prod_symm _ ht).trans (integral_congr_ae ?_)
  filter_upwards [ht.prod_left_ae] with k hk
  refine (integral_prod _ hk).trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_))
  change (∫ m, g (p ((u, m), k)) ∂X.μM.withDensity δ) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun m => by simp [δ, inverseModulus, p])

/-- Convolution in the variable of the normalized section with the original
ambient Haar measure. -/
def leviConvolution {φ : A → ℂ} (hφ : X.IsForm φ) (f : CompactTest F G) (x : A) : L² :=
  ∫ y, f.val y • X.leviAt hφ (x * y) ∂dg

private theorem density_smul_half (m : B) (z : ℂ) (v : L²) :
    inverseModulus X.l m • (z • (parameterPower F X.P (halfModulusParameter F X.P)
      (map F M X.P X.l m) • v)) =
    (parameterPower F X.P (0 - halfModulusParameter F X.P) (map F M X.P X.l m) * z) • v := by
  have h : -modulusParameter F X.P + halfModulusParameter F X.P =
      0 - halfModulusParameter F X.P :=
    eq_sub_iff_add_eq.mpr neg_modulus_add_half_add_half
  have e (t : L²) : inverseModulus X.l m • t = (inverseModulus X.l m : ℂ) • t :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [e, ofReal_inverseModulus]
  simp only [smul_smul]
  rw [mul_left_comm _ z, ← parameterPower_add, h, mul_comm z]

/-- The zero-parameter parabolic kernel applied to the normalized compact
slices computes convolution of the adelic section at each compact point. -/
theorem leviConvolution_eq_kernel {φ : A → ℂ} (hφ : X.IsForm φ) (f : CompactTest F G)
    (v : D.K → Disc) (hv : ∀ k, (v k : L²) = X.leviSection hφ k) (k : D.K) :
    X.leviConvolution hφ f k.val = ∫ t : D.K, X.parabolicKernelEntry 0 f (k, t) (v t) ∂dk := by
  let g : A → L² := fun y => f.val (k.val⁻¹ * y) • X.leviAt hφ y
  have hc : Continuous g := (f.property.1.1.comp (continuous_const.mul continuous_id)).smul
    (X.continuous_leviAt hφ)
  have hs : HasCompactSupport (fun y => f.val (k.val⁻¹ * y)) :=
    f.property.2.1.comp_isClosedEmbedding (Homeomorph.mulLeft k.val⁻¹).isClosedEmbedding
  have hi : Integrable g dg := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.smul_right (f' := X.leviAt hφ) hs)
  have he : X.leviConvolution hφ f k.val = ∫ y, g y ∂dg := by
    rw [← integral_mul_left_eq_self g k.val]
    simp only [leviConvolution, g, inv_mul_cancel_left]
  rw [he, X.integral_iwasawa hc hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [parabolicKernelEntry]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  dsimp only [g]
  rw [leviAt_iwasawa, hv, density_smul_half, InducedInnerProductIntegrable.map_comp_apply]
  simp only [mul_assoc]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
