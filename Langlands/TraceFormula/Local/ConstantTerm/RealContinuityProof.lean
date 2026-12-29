import Langlands.TraceFormula.Local.ConstantTerm.RealTestContinuity
import Langlands.TraceFormula.Local.ConstantTerm.RealContinuity
import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Langlands.Analysis.Local.QuotientAutomorphismProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The normalized constant term as a continuous operator on real manifold tests -/

noncomputable section

open MeasureTheory Topology Set Filter
open scoped Manifold ContDiff Distributions NNReal Pointwise

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Endoscopy Langlands.Stabilization.Local.WeightedReal
open ManifoldTestFunction Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

/-- Smooth dependence near a parameter where one compact set suffices for integration.
The parameter of the kernel coming from the integration variable need only be continuous. -/
private theorem smooth_integral_at
    {E : Type*} {V : Type*} {H : Type*} {H' : Type*} {M : Type*} {N : Type*} {Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (J : ModelWithCorners ℝ V H') [J.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasureOnCompacts μ] (w : Q → ℂ) (hw : Continuous w)
    (j : Q → N) (hj : Continuous j) (g : M × N → ℂ)
    (hg : ContMDiff (I.prod J) 𝓘(ℝ, ℂ) ∞ g)
    (p : M) {W : Set Q} (hW : IsCompact W)
    (hz : ∀ᶠ m in 𝓝 p, ∀ q ∉ W, g (m, j q) = 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun m => ∫ q, w q * g (m, j q) ∂μ) p := by
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let η : Measure W := μ.comap Subtype.val
  have : IsFiniteMeasure η := by
    constructor
    rw [show η = μ.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe hW.measurableSet).comap_apply]
    simpa using hW.measure_lt_top (μ := μ)
  let w' : C(W, ℂ) := ⟨fun q => w q.val, hw.comp continuous_subtype_val⟩
  let j' : C(W, N) := ⟨fun q => j q.val, hj.comp continuous_subtype_val⟩
  apply ((contMDiff_boundarylessWeightedIntegral J η w' j' I g hg) p).congr_of_eventuallyEq
  filter_upwards [hz] with m hm
  have hoff (q : Q) (hq : q ∉ W) : w q * g (m, j q) = 0 := by rw [hm q hq, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    ← integral_subtype_comap hW.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change w q.val * g (m, j q.val) = g (m, j q.val) * w q.val
  exact mul_comm _ _

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  {Y : Type z} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)

/-- Project the compact preimage of the conjugates of the input bound onto the
Levi space and the full parameter space of the integral. -/
private theorem compact_coordinates {S : Set X} (hS : IsCompact S) :
    ∃ (T : Set Y) (W : Set (P.U × P.K)), IsCompact T ∧ IsCompact W ∧
      ∀ y (q : P.U × P.K), B.conj q.2.val (B.right (P.j y) q.1.val) ∈ S → y ∈ T ∧ q ∈ W := by
  let D := (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ⁻¹'
      ((fun q : G × X => B.conj q.1⁻¹ q.2) '' ((P.K : Set G) ×ˢ S))
  have hD : IsCompact D := P.product.isCompact_preimage ((P.compact.prod hS).image
    ((ParabolicChart.continuous_conj B P.ambient).comp (continuous_fst.inv.prodMk continuous_snd)))
  refine ⟨_, _, hD.image continuous_fst,
    (hD.image continuous_snd).prod (show IsCompact (univ : Set P.K) from isCompact_univ), ?_⟩
  intro y q h
  have hm : (y, q.1) ∈ D :=
    ⟨(q.2.val, _), ⟨q.2.property, h⟩, ParabolicChart.conj_inv_conj B q.2.val _⟩
  exact ⟨⟨_, hm, rfl⟩, ⟨_, hm, rfl⟩, mem_univ _⟩

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [MeasurableSpace M]
  (dg : Measure G) (dm : Measure M) (χ : G →* ℂˣ) (hχ : Continuous χ)

omit [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G] in
/-- Only finiteness on compact sets is needed from the Iwasawa measure. -/
private theorem radical_finite_on_compacts : IsFiniteMeasureOnCompacts (P.radicalMeasure dg dm) := by
  unfold IwasawaChart.radicalMeasure
  split
  · rename_i h
    obtain ⟨du, hu, dk, hk, he⟩ := h.choose_spec.1
    rw [he]
    infer_instance
  · infer_instance

omit [LocallyCompactSpace G] in
include hχ in
private theorem integrable_kernel [T2Space G] [SecondCountableTopology G]
    (f : X → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) (y : Y) :
    Integrable (fun q : P.U × P.K => (χ q.2.val : ℂ) *
      f (B.conj q.2.val (B.right (P.j y) q.1.val))) (P.radicalMeasure dg dm) := by
  have := radical_finite_on_compacts P dg dm
  obtain ⟨_, W, _, hW, hb⟩ := compact_coordinates P hs
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hW ?_)
  · exact (Units.continuous_val.comp (hχ.comp (continuous_subtype_val.comp continuous_snd))).mul
      (hf.comp ((ParabolicChart.continuous_conj B P.ambient).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (P.product.continuous.comp (continuous_const.prodMk continuous_fst)))))
  · intro q hq
    by_contra hn
    exact hq (hb y q (subset_tsupport f (right_ne_zero_of_mul hn))).2

include hχ in
theorem constantTerm_add [T2Space G] [SecondCountableTopology G]
    (f g : X → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : Continuous g) (ht : HasCompactSupport g) (y : Y) :
    P.constantTerm dg dm χ (f + g) y =
      P.constantTerm dg dm χ f y + P.constantTerm dg dm χ g y := by
  unfold LeviChart.constantTerm
  simp only [Pi.add_apply, mul_add]
  rw [integral_add (integrable_kernel P dg dm χ hχ f hf hs y)
    (integrable_kernel P dg dm χ hχ g hg ht y), mul_add]

theorem constantTerm_smul (c : ℂ) (f : X → ℂ) (y : Y) :
    P.constantTerm dg dm χ (c • f) y = c * P.constantTerm dg dm χ f y := by
  unfold LeviChart.constantTerm
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  rw [integral_const_mul, mul_left_comm]

theorem constantTerm_support_bound (S : Set X) (hS : IsCompact S) :
    ∃ T : Set Y, IsCompact T ∧ ∀ f : X → ℂ, (∀ x, f x ≠ 0 → x ∈ S) →
      ∀ y, P.constantTerm dg dm χ f y ≠ 0 → y ∈ T := by
  obtain ⟨T, _, hT, _, hb⟩ := compact_coordinates P hS
  refine ⟨T, hT, fun f hf y hn => ?_⟩
  by_contra hy
  have hz (q : P.U × P.K) : f (B.conj q.2.val (B.right (P.j y) q.1.val)) = 0 := by
    by_contra h
    exact hy (hb y q (hf _ h)).1
  exact hn (by simp [LeviChart.constantTerm, hz])

include hχ in
theorem continuous_constantTerm_eval [T2Space G] [SecondCountableTopology G]
    {A : Type*} [TopologicalSpace A]
    (f : A → X → ℂ) (hf : Continuous (Function.uncurry f))
    (S : Set X) (hS : IsCompact S) (hs : ∀ a x, f a x ≠ 0 → x ∈ S) (y : Y) :
    Continuous fun a => P.constantTerm dg dm χ (f a) y := by
  have := radical_finite_on_compacts P dg dm
  obtain ⟨_, W, _, hW, hb⟩ := compact_coordinates P hS
  let F := fun a (q : P.U × P.K) =>
    (χ q.2.val : ℂ) * f a (B.conj q.2.val (B.right (P.j y) q.1.val))
  have hF : Continuous (Function.uncurry F) := by
    have hk : Continuous (fun q : A × P.U × P.K => q.2.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact (Units.continuous_val.comp (hχ.comp hk)).mul
      (hf.comp (continuous_fst.prodMk ((ParabolicChart.continuous_conj B P.ambient).comp
        (hk.prodMk (P.product.continuous.comp
          (continuous_const.prodMk (continuous_fst.comp continuous_snd)))))))
  have hoff : ∀ a q, q ∉ W → F a q = 0 := by
    intro a q h
    by_contra hn
    exact h (hb y q (hs a _ (right_ne_zero_of_mul hn))).2
  unfold LeviChart.constantTerm
  exact continuous_const.mul (continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := F) (μ := P.radicalMeasure dg dm) hW hF.continuousOn (fun a q _ => hoff a q)))

section Smooth

variable [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace M]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [ChartedSpace H G] [LieGroup I ∞ G]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H' : Type w} [TopologicalSpace H'] (J : ModelWithCorners ℝ V H') [J.Boundaryless]
    [ChartedSpace H' M] [LieGroup J ∞ M]

omit [MeasurableSpace M] [SecondCountableTopology G] in
set_option maxHeartbeats 800000 in
/-- Conjugating a bump on the ambient group computes the Haar modulus on the
radical. This does not require charts on the radical. -/
private theorem smooth_orbit_root (hi : ContMDiff J I ∞ P.i) (y : Y) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun m => (NNReal.sqrt (P.modulus (C.left m y)) : ℂ)) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction I (1 : G)))
  let F (u : P.U) := b (P.adU y u).val
  let c := ∫ u, F u ∂(Measure.haar : Measure P.U)
  have hc : 0 < c := by
    have hf : Continuous F := b.continuous.comp
      (continuous_subtype_val.comp (P.adU y).continuous)
    have hfs : HasCompactSupport F :=
      (b.hasCompactSupport.comp_isClosedEmbedding P.closed.isClosedEmbedding_subtypeVal).comp_homeomorph
        (P.adU y).toHomeomorph
    exact hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) hfs
      (fun _ => b.nonneg) (by simp [F])
  let d := fun m => (P.modulus (C.left m y) : ℝ)
  let g := fun p : M × G => b ((P.i p.1)⁻¹ * p.2 * P.i p.1)
  have hscale (m : M) : d m * c = ∫ u : P.U, g (m, u.val) ∂Measure.haar := by
    have he (u : P.U) : g (m, (P.adU (C.left m y) u).val) = F u := by
      unfold g F
      rw [P.adU_apply, P.left, B.ad_left, P.adU_apply]
      change b ((P.i m)⁻¹ * (P.i m * B.ad (P.j y) u.val * (P.i m)⁻¹) * P.i m) = _
      simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    have h := Langlands.QuotientIntegration.mulEquivHaarChar_mul_integral_comp
      Measure.haar (P.adU (C.left m y)) (fun u => g (m, u.val))
    simp only [he] at h
    exact h
  have hg : ContMDiff (J.prod I) 𝓘(ℝ, ℂ) ∞ (fun p => (g p : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (b.contMDiff.comp
      (((hi.comp contMDiff_fst).inv.mul contMDiff_snd).mul (hi.comp contMDiff_fst)))
  have hd : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun m => ((d m * c : ℝ) : ℂ)) := by
    intro p
    obtain ⟨K, hK, hp⟩ := exists_compact_mem_nhds p
    let L := P.i '' K
    have hL : IsCompact L := hK.image P.i.continuous
    let W := (Subtype.val : P.U → G) ⁻¹' (L * tsupport b * L⁻¹)
    have hW : IsCompact W := P.closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hL.mul b.hasCompactSupport).mul hL.inv)
    have hz : ∀ᶠ m in 𝓝 p, ∀ u : P.U, u ∉ W → (g (m, u.val) : ℂ) = 0 := by
      filter_upwards [hp] with m hm
      intro u hu
      have hmi : P.i m ∈ L := mem_image_of_mem P.i hm
      have hnot : (P.i m)⁻¹ * u.val * P.i m ∉ tsupport b := by
        intro hb
        apply hu
        exact ⟨_, ⟨_, hmi, _, hb, rfl⟩, (P.i m)⁻¹, Set.inv_mem_inv.mpr hmi,
          by simp [mul_assoc]⟩
      change (b ((P.i m)⁻¹ * u.val * P.i m) : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
    have h := smooth_integral_at J I (Measure.haar : Measure P.U) (fun _ => 1) continuous_const
      (Subtype.val : P.U → G) continuous_subtype_val (fun t => (g t : ℂ)) hg p hW hz
    simpa only [one_mul, integral_complex_ofReal, ← hscale] using h
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re / c) :=
    Complex.reCLM.contDiff.div_const c
  have hd' : ContMDiff J 𝓘(ℝ, ℝ) ∞ d := by
    have heq : d = (fun z : ℂ => z.re / c) ∘ (fun m => ((d m * c : ℝ) : ℂ)) := by
      funext m
      simp only [Function.comp_apply, Complex.ofReal_re, mul_div_cancel_right₀ _ hc.ne']
    rw [heq]
    exact hre.contMDiff.comp hd
  have hs : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun m => Real.sqrt (d m)) := by
    intro m
    have hn : d m ≠ 0 := (NNReal.coe_pos.mpr (mulEquivHaarChar_pos (P.adU (C.left m y)))).ne'
    exact (Real.contDiffAt_sqrt hn).contMDiffAt.comp m (hd' m)
  change ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun m => ((NNReal.sqrt (P.modulus (C.left m y)) : ℝ) : ℂ))
  simp only [Real.coe_sqrt]
  exact Complex.ofRealCLM.contDiff.contMDiff.comp hs

include hχ in
set_option maxHeartbeats 800000 in
theorem smooth_constantTerm_boundaryless (hi : ContMDiff J I ∞ P.i)
    (f : X → ℂ) (hf : SmoothFunction B I f) (hs : HasCompactSupport f) :
    SmoothFunction C J (P.constantTerm dg dm χ f) := by
  intro y
  have := radical_finite_on_compacts P dg dm
  obtain ⟨_, W, _, hW, hb⟩ := compact_coordinates P hs
  let w := fun q : P.U × P.K => (χ q.2.val : ℂ)
  have hw : Continuous w := Units.continuous_val.comp
    (hχ.comp (continuous_subtype_val.comp continuous_snd))
  let j := fun q : P.U × P.K => (q.2.val⁻¹, B.ad (P.j y) (q.1.val * q.2.val))
  have hj : Continuous j := (continuous_subtype_val.comp continuous_snd).inv.prodMk
    ((B.continuousAd P.ambient (P.j y)).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))
  let g := fun p : M × G × G => f (B.left (p.2.1 * P.i p.1 * p.2.2) (P.j y))
  have hg : ContMDiff (J.prod (I.prod I)) 𝓘(ℝ, ℂ) ∞ g :=
    (hf (P.j y)).comp (((contMDiff_fst.comp contMDiff_snd).mul
      (hi.comp contMDiff_fst)).mul (contMDiff_snd.comp contMDiff_snd))
  have he (m : M) (q : P.U × P.K) :
      f (B.conj q.2.val (B.right (P.j (C.left m y)) q.1.val)) = g (m, j q) := by
    unfold g j
    rw [P.left, TwistedSpace.conj, B.commute, ← B.right_mul, B.commute,
      B.right_eq_left_ad (P.j y), B.mul_left, B.mul_left]
  have hz (m : M) (q : P.U × P.K) (hq : q ∉ W) : g (m, j q) = 0 := by
    rw [← he]
    by_contra hn
    exact hq (hb _ q (subset_tsupport f hn)).2
  have hsm : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun m => ∫ q, w q * g (m, j q) ∂P.radicalMeasure dg dm) :=
    fun p => smooth_integral_at J (I.prod I) (P.radicalMeasure dg dm) w hw j hj g hg p hW
      (Eventually.of_forall hz)
  unfold LeviChart.constantTerm
  simp_rw [he]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
    ((smooth_orbit_root P I J hi y).prodMk_space hsm)

end Smooth

set_option maxHeartbeats 1200000 in
theorem realContinuity : RealContinuityStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ E _ _ _ _ _ _ X _ _
    M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ Y _ _ B C P _ _ hi dg _ dm _ χ hχ x₀ y₀
  let := testTopology E G
  let := testTopology V M
  let e := B.chartHomeomorph P.ambient x₀
  let d := C.chartHomeomorph P.leviTopological y₀
  let F := fun f : ManifoldTestFunction 𝓘(ℝ, E) G => f.val ∘ e.symm
  have hc (f) : Continuous (F f) := f.property.1.continuous.comp e.symm.continuous
  have hs (f) : HasCompactSupport (F f) := f.property.2.comp_homeomorph e.symm
  have hf (f) : SmoothFunction B 𝓘(ℝ, E) (F f) := by
    intro x
    obtain ⟨g, rfl⟩ := e.surjective x
    have he (a : G) : F f (B.left a (e g)) = f.val (a * g) := by
      change f.val (e.symm (B.left a (B.left g x₀))) = _
      rw [← B.mul_left]
      exact congrArg f.val (e.symm_apply_apply _)
    simp_rw [he]
    exact f.property.1.comp (contMDiff_id.mul contMDiff_const)
  have hcompact (f) : HasCompactSupport (P.constantTerm dg dm χ (F f)) := by
    obtain ⟨W, hW, hw⟩ := constantTerm_support_bound P dg dm χ _ (hs f)
    exact HasCompactSupport.intro hW fun y hy => by
      by_contra hn
      exact hy (hw (F f) (fun _ h => subset_tsupport (F f) h) y hn)
  let T : ManifoldTestFunction 𝓘(ℝ, E) G →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, V) M := {
    toFun := fun f => ⟨P.constantTerm dg dm χ (F f) ∘ d,
      smooth_constantTerm_boundaryless P dg dm χ hχ 𝓘(ℝ, E) 𝓘(ℝ, V) hi _ (hf f) (hs f) y₀,
      (hcompact f).comp_homeomorph d⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      funext m
      exact constantTerm_add P dg dm χ hχ _ _ (hc f) (hs f) (hc g) (hs g) (d m)
    map_smul' := by
      intro c f
      apply Subtype.ext
      funext m
      exact constantTerm_smul P dg dm χ c (F f) (d m) }
  have hmem (f : ManifoldTestFunction 𝓘(ℝ, E) G) {S : Set G} (h : tsupport f.val ⊆ S)
      (x : X) (hx : F f x ≠ 0) : x ∈ e '' S :=
    ⟨e.symm x, h (subset_tsupport _ hx), e.apply_symm_apply x⟩
  have hT : Continuous T := by
    apply continuous_test_of_chart_eval
    · intro S hS
      obtain ⟨W, hW, hw⟩ := constantTerm_support_bound P dg dm χ _ (hS.image e.continuous)
      refine ⟨_, hW.image d.symm.continuous, fun f h => closure_minimal ?_
        (hW.image d.symm.continuous).isClosed⟩
      intro m hm
      exact ⟨d m, hw _ (hmem f h) (d m) hm, d.symm_apply_apply m⟩
    · intro p K hK m
      exact continuous_constantTerm_eval P dg dm χ hχ
        (fun f => F (ofChartTest 𝓘(ℝ, E) p K hK f))
        ((continuous_chart_eval p hK).comp
          (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
        _ ((isCompact_chartTestSupport 𝓘(ℝ, E) p K hK).image e.continuous)
        (fun f => hmem _ (tsupport_ofChartTest_subset 𝓘(ℝ, E) p K hK f)) (d m)
  refine ⟨T, ⟨fun _ _ => rfl, hT, ?_⟩, ?_⟩
  · intro n H hH
    let := almostCompactTopology V (Fin n → ℝ) H
    exact (continuous_includeCompactTest V (Fin n → ℝ) hH).comp hT
  · intro T' h
    exact LinearMap.ext fun f => Subtype.ext (funext (h.1 f))

end Langlands.TraceFormula.Local.ConstantTerm
