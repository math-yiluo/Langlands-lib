import Langlands.TraceFormula.GeometricKernel.NormOne
import Langlands.Global.AdelicNormOneProjectionSmooth
import Langlands.Global.AdelicSmoothConvolutionApproximation
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.GroupScheme.Reductive.LocalSplitCommonTorus

/-! # Smooth mass-one lifts from the norm-one subgroup -/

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
local notation "dz" => positiveCentreHaarMeasure F G hG
local notation "π₁" => canonicalNormOneProjection hG
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "B" => FiniteAdelicGroupPoints F G
local notation "T₀" => canonicalTorus F G
local notation "i₀" => canonicalComponent F G
local notation "hs₀" => isSplitComponent_canonicalComponent F G
local notation "hi₀" => canonical_characterRestrict_injective F G centralSplitTorusCharacter hG

/-- In every finite fibre the canonical norm-one projection has a smooth
infinite component and leaves the finite component unchanged. -/
theorem canonicalProjection_pair {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) (b : B) :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ∃ p : M → M, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d) ∞ p ∧
      ∀ x : M, (π₁ (pair F G x b)).val = pair F G (p x) b := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  classical
  obtain ⟨W, hW, ⟨e₀⟩⟩ := (hs₀).1.1.1
  let : Fintype W := Fintype.ofFinite W
  let r := Fintype.card W
  let t : ULift (Fin r) ≃ W := Equiv.ulift.trans (Fintype.equivFin W).symm
  let e : (T₀).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ t)
  let := canonical_finiteIndex F G hG
  let pr := normOneProjection F G T₀ i₀ hi₀ _ e (hs₀).1.2
  have he (g : A) : π₁ g = pr g := by
    let a := positiveFactor F G T₀ i₀ hi₀ _ e g
    have ha : positivePointMap F G T₀ i₀ a ∈ Z := by
      rw [canonicalSubgroup_eq_imageSubgroup F G]
      exact ⟨a.val, a.property, rfl⟩
    have hc := congrArg Prod.snd (centreCoordinates_apply hG ⟨_, ha⟩ (pr g))
    change π₁ (positivePointMap F G T₀ i₀ a * ((positivePointMap F G T₀ i₀ a)⁻¹ * g)) = pr g at hc
    rwa [mul_inv_cancel_left] at hc
  let P := infiniteNormOneProjection F G T₀ i₀ hi₀ e (hs₀).1.2
  have hp : ContMDiff I I ∞ P :=
    contMDiff_infiniteNormOneProjection F G T₀ i₀ hi₀ e (hs₀).1.2 hsmooth
  let y := infinite F G (pr (ofFinite F G b)).val
  refine ⟨fun x => P x * y, hp.mul contMDiff_const, fun x => ?_⟩
  rw [he]
  exact normOneProjection_pair F G T₀ i₀ hi₀ e (hs₀).1.2 x b

private theorem centre_infinite (g : A) :
    infinite F G (centreCoordinates hG g).1.val =
      infinite F G g * (infinite F G (π₁ g).val)⁻¹ := by
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG g
  have he := centreCoordinates_apply hG a (π₁ g)
  rw [← ha] at he
  rw [he]
  conv_rhs => lhs; rw [ha, map_mul]
  rw [mul_inv_cancel_right]

include hG

private theorem finite_centre (z : Z) : finite F G z.val = 1 := by
  obtain ⟨a, rfl⟩ := (positiveCentreEquiv F G hG).surjective z
  exact RepresentationGrowth.finite_positivePointMap F T₀ i₀ (hs₀).1.1.1 a

private theorem compact_centre_bump {u : M → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun z : Z => u (infinite F G z.val)) := by
  let j := fun x : M => (centreCoordinates hG (ofInfinite F G x)).1
  have hj : Continuous j := (centreCoordinates hG).continuous.fst.comp (ofInfinite F G).continuous
  have hc := (show IsCompact (tsupport u) from hu).image hj
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro z hz
  refine ⟨infinite F G z.val, subset_tsupport u hz, ?_⟩
  have he : ofInfinite F G (infinite F G z.val) = z.val := by
    apply (split F G).injective
    simp only [split_apply, infinite_ofInfinite, finite_ofInfinite, finite_centre hG]
  unfold j
  rw [he]
  simpa using congrArg Prod.fst (centreCoordinates_apply hG z 1)

private theorem fibreLift_stabilizers (w : Z → ℂ) {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    ∃ L : Subgroup B, IsOpen (L : Set B) ∧ ∀ l ∈ L, ∀ x : A,
      fibreLift hG w f (x * ofFinite F G l) = fibreLift hG w f x ∧
      fibreLift hG w f (ofFinite F G l * x) = fibreLift hG w f x := by
  obtain ⟨J, hj, _⟩ := ((finiteAdelicGroupCompactOpenBasis F G).2.mem_iff).mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : B))
  obtain ⟨R, hR, hr⟩ := hf.1.2.2
  obtain ⟨L, hL, hl⟩ := hf.2.2
  refine ⟨J.toSubgroup ⊓ R ⊓ L, (J.isOpen.inter hR).inter hL, ?_⟩
  intro l h x
  have hk : ofFinite F G l ∈ H := by
    apply compactSubgroup_le_normOneSubgroup F G
      (J.toSubgroup.map (ofFinite F G).toMonoidHom) (hj.image (ofFinite F G).continuous)
    exact ⟨l, h.1.1, rfl⟩
  let k : H := ⟨ofFinite F G l, hk⟩
  obtain ⟨z, hz⟩ := exists_canonicalSubgroup_mul_projection hG x
  have he : ∀ n : H,
      fibreLift hG w f (z.val * n.val * k.val) = fibreLift hG w f (z.val * n.val) ∧
      fibreLift hG w f (k.val * (z.val * n.val)) = fibreLift hG w f (z.val * n.val) := by
    intro n
    rw [mul_assoc, ← mul_assoc k.val,
      Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G z.property) k.val, mul_assoc]
    change fibreLift hG w f (z.val * (n * k).val) = _ ∧ fibreLift hG w f (z.val * (k * n).val) = _
    rw [fibreLift_apply hG w f z (n * k), fibreLift_apply hG w f z (k * n), fibreLift_apply]
    exact ⟨congrArg (w z * ·) (hr l h.1.2 n.val), congrArg (w z * ·) (hl l h.2 n.val)⟩
  rw [hz]
  exact he (π₁ x)

/-- One weight gives test functions for all smooth compactly supported adelic inputs. -/
theorem exists_smoothFibreWeight :
    ∃ w : Z → ℂ, Continuous w ∧ HasCompactSupport w ∧ (∫ z, w z ∂dz) = 1 ∧
      ∀ f : A → ℂ, IsAdelicTestFunction F G f → IsAdelicTestFunction F G (fibreLift hG w f) := by
  obtain ⟨d, hsmooth⟩ := hG.exists_smoothOfRelativeDimension
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  obtain ⟨b, _, _⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (1 : M)).mem_iff.mp
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : M))
  let u := fun z : Z => b (infinite F G z.val)
  have hu : Continuous u := b.continuous.comp ((infinite F G).continuous.comp continuous_subtype_val)
  have hc : HasCompactSupport u := compact_centre_bump hG b.hasCompactSupport
  have h1 : u 1 ≠ 0 := by simp [u]
  have hpos : 0 < ∫ z, u z ∂dz :=
    hu.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun _ => b.nonneg) h1
  let m : ℂ := (∫ z, u z ∂dz : ℝ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let w := fun z : Z => (u z : ℂ) * m⁻¹
  have hw : Continuous w := (Complex.continuous_ofReal.comp hu).mul continuous_const
  have hwc : HasCompactSupport w := (hc.comp_left Complex.ofReal_zero).mul_right
  refine ⟨w, hw, hwc, ?_, ?_⟩
  · unfold w
    rw [integral_mul_const, integral_complex_ofReal]
    exact mul_inv_cancel₀ hm
  intro f hf
  obtain ⟨L, hL, hbi⟩ := fibreLift_stabilizers hG w hf
  refine ⟨⟨fibreLift_continuous hG hw hf.1.1, ?_, L, hL, fun l hl x => (hbi l hl x).1⟩,
    fibreLift_hasCompactSupport hG hwc hf.2.1, L, hL, fun l hl x => (hbi l hl x).2⟩
  intro y
  obtain ⟨p, hp, he⟩ := canonicalProjection_pair hG hsmooth y
  have hplot : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : M => f (pair F G x y)) :=
    (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.1.2.1 y)
  have hq : ContMDiff I I ∞ (fun x : M => x * (p x)⁻¹) := contMDiff_id.mul hp.inv
  have hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : M => (b (x * (p x)⁻¹) : ℂ)) :=
    Complex.ofRealCLM.contMDiff.comp (b.contMDiff.comp hq)
  apply (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
  have hscaled : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : M => (b (x * (p x)⁻¹) : ℂ) * m⁻¹) :=
    contDiff_mul.contMDiff.comp (hb.prodMk_space contMDiff_const)
  apply (contDiff_mul.contMDiff.comp (hscaled.prodMk_space (hplot.comp hp))).congr
  intro x
  simp only [functionInfiniteSlice, fibreLift, w, u, normOnePullback, centre_infinite, he,
    infinite_pair, Function.comp_apply]

/-- A fixed normalized weight whose lifts preserve the adelic test space. -/
def smoothWeight : Z → ℂ := (exists_smoothFibreWeight hG).choose

theorem integral_smoothWeight : (∫ z, smoothWeight hG z ∂dz) = 1 :=
  (exists_smoothFibreWeight hG).choose_spec.2.2.1

theorem continuous_smoothWeight : Continuous (smoothWeight hG) :=
  (exists_smoothFibreWeight hG).choose_spec.1

theorem hasCompactSupport_smoothWeight : HasCompactSupport (smoothWeight hG) :=
  (exists_smoothFibreWeight hG).choose_spec.2.1

theorem fibreLift_isTest {f : A → ℂ} (hf : IsAdelicTestFunction F G f) :
    IsAdelicTestFunction F G (fibreLift hG (smoothWeight hG) f) :=
  (exists_smoothFibreWeight hG).choose_spec.2.2.2 f hf

/-- The compact bound on the ambient support only needs to see the restriction. -/
theorem exists_support_fibreLift (Ω : Set H) (hΩ : IsCompact Ω) :
    ∃ C : Set A, IsCompact C ∧ ∀ f : A → ℂ, Function.support (fun x : H => f x.val) ⊆ Ω →
      Function.support (fibreLift hG (smoothWeight hG) f) ⊆ C := by
  have hc := ((hasCompactSupport_smoothWeight hG).prod hΩ).image
    (centreCoordinates hG).symm.continuous
  refine ⟨_, hc, fun f hf x hx => ?_⟩
  change fibreLift hG (smoothWeight hG) f x ≠ 0 at hx
  rw [fibreLift, normOnePullback, ← centreCoordinates_snd] at hx
  obtain ⟨hz, hn⟩ := mul_ne_zero_iff.mp hx
  exact ⟨centreCoordinates hG x, ⟨subset_tsupport _ hz, hf hn⟩,
    (centreCoordinates hG).symm_apply_apply x⟩

end Langlands.TraceFormula.GeometricKernel.Adelic
