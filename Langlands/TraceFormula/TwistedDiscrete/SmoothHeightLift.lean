import Langlands.TraceFormula.TwistedDiscrete.HeightFourierRegularity
import Langlands.Global.AdelicNormOneProjectionSmooth
import Langlands.Automorphic.GroupSchemeInvariantForms

/-! # Fourier regularity of compactly supported smooth adelic tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
private theorem smooth_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → A → ℂ} {p : E × A} (h : ContDiffAt ℝ ∞ (Function.uncurry ψ) p) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun q : E × A => iteratedFDeriv ℝ n (ψ q.1) q.2) p := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ A ℂ).symm.contDiff.contDiffAt.comp p h
  | succ n ih =>
    have hd : ContDiffAt ℝ ∞ (fun q : E × A => fderiv ℝ (iteratedFDeriv ℝ n (ψ q.1)) q.2) p := by
      apply ContDiffAt.fderiv (f := fun q : E × A => iteratedFDeriv ℝ n (ψ q.1))
        (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
      exact ih.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => A) ℂ).symm.contDiff.contDiffAt.comp p hd

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G}
  (B : Datum hG A) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

/-- The archimedean component of the lift of the fixed height directions. -/
def Datum.infiniteLift (x : A) : H∞ := infinite F G (B.lift x)

theorem Datum.finite_lift (x : A) : finite F G (B.lift x) = 1 := by
  have hm := B.lift_mem x
  rw [canonicalSubgroup_eq_imageSubgroup] at hm
  obtain ⟨a, ha, he⟩ := hm
  rw [← he]
  exact RepresentationGrowth.finite_positivePointMap F (canonicalTorus F G) (canonicalComponent F G)
    (isSplitComponent_canonicalComponent F G).1.1.1 ⟨a, ha⟩

theorem Datum.contMDiff_infiniteLift :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, smoothModel F d) ∞ B.infiniteLift := by
  classical
  intro _ _
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hi : Function.Injective (characterRestrict i) :=
    canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F G hG
  obtain ⟨I, _, ⟨e₀⟩⟩ := (isSplitComponent_canonicalComponent F G).1.1.1
  let : Fintype I := Fintype.ofFinite I
  let r := Fintype.card I
  let w : ULift (Fin r) ≃ I := Equiv.ulift.trans (Fintype.equivFin I).symm
  let e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ w)
  obtain ⟨n, _, χ, heq⟩ := exists_logarithmicPoint_eq_positiveFactor F G T i hi e
  let L (x : A) (j : ULift (Fin r)) := B.embed x (χ j) / (n : ℝ)
  have hL : ContDiff ℝ ∞ L := by
    apply contDiff_pi.mpr
    intro j
    exact ((dualEval F G (χ j)).comp B.embed).toContinuousLinearMap.contDiff.div_const _
  have hpoint (x : A) : B.lift x = logarithmicPoint F G T i e (L x) := by
    have h := heq (B.lift x)
    simp only [B.log_lift] at h
    refine Eq.trans ?_ h
    have hm := B.lift_mem x
    rw [canonicalSubgroup_eq_imageSubgroup] at hm
    obtain ⟨a, ha, he⟩ := hm
    rw [← he]
    exact (congrArg (positivePointMap F G T i)
      (positiveFactor_positivePointMap F G T i hi _ e ⟨a, ha⟩)).symm
  convert (contMDiff_infinite_logarithmicPoint F G T i e hsmooth).comp hL.contMDiff using 1
  funext x
  exact congrArg (infinite F G) (hpoint x)

variable {f : AdelicGroupPoints F G → ℂ}

include hsmooth in
theorem Datum.smooth_mul_lift (hf : IsAdelicSmoothFunction F G f) (g : H) :
    ContDiff ℝ ∞ (fun x => f (g * B.lift x)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  have hs := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 (finite F G g))
  have hpath : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, smoothModel F d) ∞
      (fun x => infinite F G g * B.infiniteLift x) :=
    contMDiff_const.mul (B.contMDiff_infiniteLift hsmooth)
  convert (hs.comp hpath).contDiff using 1
  funext x
  change f (g * B.lift x) = f (pair F G (infinite F G g * infinite F G (B.lift x)) (finite F G g))
  rw [← map_mul, show finite F G g = finite F G (g * B.lift x) by
    rw [map_mul, B.finite_lift, mul_one], pair_projections]

include hsmooth in
private theorem continuous_heightDerivative_pair (hf : IsAdelicSmoothFunction F G f)
    (b : Hf) (n : ℕ) : Continuous (fun a : H∞ => B.heightDerivative f n (pair F G a b)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  have hs := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (hf.2.1 b)
  rw [continuous_iff_continuousAt]
  intro a
  let e := chartAt (smoothModel F d) a
  have ha : a ∈ e.source := mem_chart_source _ _
  have he : ContMDiffAt I I ∞ e.symm (e a) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) (e.map_source ha)
  let ψ (y : smoothModel F d) (x : A) := B.splitTest f (pair F G (e.symm y) b, x)
  let p : smoothModel F d × A := (e a, 0)
  have hp : ContDiffAt ℝ ∞ (Function.uncurry ψ) p := by
    have hpath : ContMDiffAt 𝓘(ℝ, smoothModel F d × A) I ∞
        (fun q => e.symm q.1 * B.infiniteLift q.2) p :=
      (he.comp p contDiffAt_fst.contMDiffAt).mul
        ((B.contMDiff_infiniteLift hsmooth).contMDiffAt.comp p contDiffAt_snd.contMDiffAt)
    have heq : Function.uncurry ψ = fun q : smoothModel F d × A =>
        (centralDeterminant B.θa : ℂ)⁻¹ * functionInfiniteSlice F G f b (e.symm q.1 * B.infiniteLift q.2) := by
      funext q
      simp only [Function.uncurry, ψ, Datum.splitTest, pair_mul_right, B.finite_lift, mul_one,
        functionInfiniteSlice, Datum.infiniteLift]
    rw [heq]
    exact contDiffAt_const.mul (hs.contMDiffAt.comp p hpath).contDiffAt
  have hc : ContinuousAt (fun y => ‖iteratedFDeriv ℝ n (ψ y) 0‖) (e a) :=
    ((smooth_partial hp n).continuousAt.comp (x := e a)
      (continuousAt_id.prodMk continuousAt_const)).norm
  apply (hc.comp (e.continuousAt ha)).congr
  filter_upwards [e.open_source.mem_nhds ha] with y hy
  change B.heightDerivative f n (pair F G (e.symm (e y)) b) = _
  rw [e.left_inv hy]

include hsmooth in
theorem Datum.continuous_heightDerivative (hf : IsAdelicSmoothFunction F G f) (n : ℕ) :
    Continuous (B.heightDerivative f n) := by
  obtain ⟨L, hL, hinv⟩ := hf.2.2
  rw [continuous_iff_continuousAt]
  intro g
  let b := finite F G g
  have hc := (continuous_heightDerivative_pair B hsmooth hf b n).comp (infinite F G).continuous
  apply hc.continuousAt.congr
  have he : ∀ᶠ y in 𝓝 g, b⁻¹ * finite F G y ∈ L := by
    apply (continuous_const.mul (finite F G).continuous).continuousAt.eventually
    exact hL.mem_nhds (by change b⁻¹ * b ∈ L; rw [inv_mul_cancel]; exact L.one_mem)
  filter_upwards [he] with y hy
  have hrow : (fun x => B.splitTest f (pair F G (infinite F G y) b, x)) =
      fun x => B.splitTest f (y, x) := by
    funext x
    simp only [Datum.splitTest]
    rw [← hinv _ hy (pair F G (infinite F G y) b * B.lift x)]
    rw [pair_mul_right, B.finite_lift, mul_one, ofFinite_eq_pair, pair_mul, mul_one,
      mul_inv_cancel_left]
    rw [← map_mul, show finite F G y = finite F G (y * B.lift x) by
      rw [map_mul, B.finite_lift, mul_one], pair_projections]
  exact congrArg (fun ψ => ‖iteratedFDeriv ℝ n ψ 0‖) hrow

variable [MeasurableSpace A] [BorelSpace A] {B}

include hsmooth in
/-- Fourier regularity holds for every smooth compactly supported adelic test. -/
theorem Slice.fourierRegular_of_adelicSmooth (S : Slice B)
    (hf : IsAdelicSmoothFunction F G f) (hk : HasCompactSupport f) : S.FourierRegular f :=
  S.fourierRegular_of_compact hf.1 hk (B.smooth_mul_lift hsmooth hf)
    (B.continuous_heightDerivative hsmooth hf)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
