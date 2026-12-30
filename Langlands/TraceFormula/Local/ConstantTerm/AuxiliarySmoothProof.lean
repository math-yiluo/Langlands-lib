import Langlands.TraceFormula.Local.ConstantTerm.AuxiliaryTests
import Langlands.TraceFormula.Local.ConstantTerm.AuxiliaryProof
import Langlands.TraceFormula.Local.ConstantTerm.SmoothScalar
import Langlands.TraceFormula.Local.ConstantTerm.CompactLift
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetProductSection

/-! # Smoothness of the auxiliary constant term in real orbit charts -/

noncomputable section

open MeasureTheory Topology
open scoped Manifold ContDiff NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm

open Langlands.Analysis Langlands.Endoscopy

universe u v w z

/-- The lift of the second parameter may be chosen in a compact set. The kernel
on the lifting space is smooth, and all lifts have the same value. -/
theorem smooth_integral_on_lifts
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (J : ModelWithCorners ℝ V H') [J.Boundaryless]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {Q : Type*} [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [BorelSpace Q]
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν]
    {G : Type*} [TopologicalSpace G] [T2Space G]
    {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A] [T2Space A]
    (π : A → G) (hp : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
    (k : Q → G) (hk : Continuous k) (W : Set Q) (hW : IsCompact W)
    (w : Q → ℂ) (hw : Continuous w)
    (F : M → Q → ℂ) (hF : ∀ m, Continuous (F m)) (hzero : ∀ m q, q ∉ W → F m q = 0)
    (j : Q × A → N) (hj : Continuous j) (g : M × N → ℂ)
    (hg : ContMDiff (I.prod J) 𝓘(ℝ, ℂ) ∞ g)
    (he : ∀ m q a, π a = k q → F m q = g (m, j (q, a))) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun m => ∫ q, w q * F m q ∂ν) := by
  obtain ⟨S, hS, hl⟩ := compact_lifts ho hs (hW.image hk)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  -- Work with all lifts in S at once, so that the lifted measure is independent of m.
  let Z := {p : W × S | π p.2.val = k p.1.val}
  have hZ : IsClosed Z := isClosed_eq (hp.comp (continuous_subtype_val.comp continuous_snd))
    (hk.comp (continuous_subtype_val.comp continuous_fst))
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let p : Z → W := fun z => z.val.1
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have sp : Function.Surjective p := by
    intro q
    obtain ⟨a, ha, e⟩ := hl (Set.mem_image_of_mem k q.property)
    exact ⟨⟨(q, ⟨a, ha⟩), e⟩, rfl⟩
  let η : Measure W := ν.comap Subtype.val
  have : IsFiniteMeasure η := by
    constructor
    rw [show η = ν.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe hW.measurableSet).comap_apply]
    simpa using hW.measure_lt_top (μ := ν)
  obtain ⟨μ, hμ, hm⟩ := compact_measure_lift p cp sp η
  let w' : C(Z, ℂ) := ⟨fun z => w (p z), hw.comp (continuous_subtype_val.comp cp)⟩
  let j' : C(Z, N) := ⟨fun z => j ((p z).val, z.val.2.val),
    hj.comp ((continuous_subtype_val.comp cp).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))⟩
  have eq : (fun m => ∫ q, w q * F m q ∂ν) =
      (fun m => ∫ z, g (m, j' z) • w' z ∂μ) := by
    funext m
    have hz (q : Q) (hq : q ∉ W) : w q * F m q = 0 := by rw [hzero m q hq, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← integral_subtype_comap hW.measurableSet]
    refine (hm (fun q => w q.val * F m q.val) ((hw.mul (hF m)).comp continuous_subtype_val)).trans ?_
    apply integral_congr_ae
    filter_upwards with z
    change w (p z) * F m (p z) = g (m, j ((p z).val, z.val.2.val)) * w (p z)
    rw [he m _ _ z.property, mul_comm]
  rw [eq]
  exact contMDiff_boundarylessWeightedIntegral J μ w' j' I g hg

/-- The test in left orbit coordinates is jointly smooth in the Levi variable
and the two group elements multiplying its image on either side. -/
theorem smooth_orbit_kernel
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ V H')
    {M G : Type*} [Group M] [TopologicalSpace M] [ChartedSpace H M]
    [Group G] [TopologicalSpace G] [ChartedSpace H' G] [LieGroup J ∞ G]
    {X : Type*} (B : TwistedSpace G X) (x : X) (i : M → G) (hi : ContMDiff I J ∞ i)
    (f : X → ℂ) (hf : SmoothFunction B J f) :
    ContMDiff (I.prod (J.prod J)) 𝓘(ℝ, ℂ) ∞ (fun p : M × G × G =>
      f (B.left (p.2.1 * i p.1 * p.2.2) x)) :=
  (hf x).comp (((contMDiff_fst.comp contMDiff_snd).mul
    (hi.comp contMDiff_fst)).mul (contMDiff_snd.comp contMDiff_snd))

/-- Express twisted conjugation of a left translate followed by a right translate
in the left orbit chart at the original point. -/
theorem orbit_kernel_eq {G X : Type*} [Group G] (B : TwistedSpace G X) (x : X)
    (a m u : G) : B.conj a (B.right (B.left m x) u) =
      B.left (a⁻¹ * m * B.ad x (u * a)) x := by
  rw [TwistedSpace.conj, B.commute, ← B.right_mul, B.commute, B.mul_left, left_ad, B.mul_left]

set_option maxHeartbeats 800000 in
/-- Smoothness in every left orbit chart follows by integrating the smooth orbit
kernel over a compact space of lifts and multiplying by the smooth normalization. -/
theorem auxiliarySmooth : AuxiliarySmoothStatement.{u,v,w,z} := by
  intro G _ _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C P
    G₁ _ _ _ _ _ _ E _ _ _ _ _ _ X₁ _ M₁ _ _ _ _ _ _ E' _ _ _ _ _ _ Y₁ _ _ B₁ C₁ Z _
    A dg _ dm _ χ hχ hC _ _ hi f hf hs y
  obtain ⟨S, hS, hfs⟩ := hs
  obtain ⟨_, U₀, _, hU, hb⟩ := P.compact_bounds hS
  let W := U₀ ×ˢ (Set.univ : Set P.K)
  have hW : IsCompact W := hU.prod isCompact_univ
  let p : M₁ → Y := fun m => A.πY (C₁.left m y)
  have hp : Continuous p := A.continuousY.comp (C₁.chartHomeomorph hC y).continuous
  have he (m x : M₁) : P.j (p (m * x)) = B.left (A.π (A.i m)) (P.j (p x)) := by
    unfold p
    rw [C₁.mul_left, ← A.projectJ, A.left, A.projectLeft, A.projectJ]
  have hroot := smooth_root_of_left 𝓘(ℝ, E') P p hp (fun m => A.π (A.i m)) he
  apply Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet.contMDiff_complex_mul hroot
  let F := fun m (q : P.U × P.K) =>
    f (A.act q.2.val (B₁.right (A.j (C₁.left m y)) (A.σ q.1)))
  have hfc : Continuous f := by
    let e := B₁.chartHomeomorph A.ambient (A.j y)
    have h' : Continuous (f ∘ e) := (hf (A.j y)).continuous
    simpa [Function.comp_assoc] using h'.comp e.symm.continuous
  have hF (m : M₁) : Continuous (F m) :=
    hfc.comp (A.continuous_argument.comp (continuous_const.prodMk continuous_id))
  have hz (m : M₁) (q : P.U × P.K) (hq : q ∉ W) : F m q = 0 := by
    by_contra hn
    have h := hfs _ hn
    rw [A.project_argument] at h
    exact hq ⟨(hb _ _ _ h).2, Set.mem_univ _⟩
  let k := fun q : P.U × P.K => q.2.val
  have hk : Continuous k := continuous_subtype_val.comp continuous_snd
  let w := fun q => (χ (k q) : ℂ)
  have hw : Continuous w := Units.continuous_val.comp (hχ.comp hk)
  let j := fun t : (P.U × P.K) × G₁ =>
    (t.2⁻¹, B₁.ad (A.j y) (A.σ t.1.1 * t.2))
  have hj : Continuous j := continuous_snd.inv.prodMk
    ((B₁.continuousAd A.ambient (A.j y)).continuous.comp
      ((A.σ.continuous.comp (continuous_fst.comp continuous_fst)).mul continuous_snd))
  change ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℂ) ∞
    (fun m => ∫ q, w q * F m q ∂P.radicalMeasure dg dm)
  have := P.toIwasawaChart.isFiniteMeasureOnCompacts_radicalMeasure dg dm
  refine smooth_integral_on_lifts 𝓘(ℝ, E') (𝓘(ℝ, E).prod 𝓘(ℝ, E))
    (P.radicalMeasure dg dm) A.π A.π.continuous A.openMap A.surjective
    k hk W hW w hw F hF hz j hj _
    (smooth_orbit_kernel 𝓘(ℝ, E') 𝓘(ℝ, E) B₁ (A.j y) A.i hi f hf) ?_
  intro m q a ha
  change A.π a = q.2.val at ha
  unfold F
  rw [← ha, A.act_lift, A.left, orbit_kernel_eq]

end Langlands.TraceFormula.Local.ConstantTerm
