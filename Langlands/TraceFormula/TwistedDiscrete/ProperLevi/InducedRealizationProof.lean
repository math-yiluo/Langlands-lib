import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionNormProof
import Langlands.Global.AdelicInducedConvolutionCenterProof
import Langlands.Global.AdelicInducedRestrictionMemLp
import Langlands.Global.RightTranslationTestFunctionSeparationProof
import Mathlib.Analysis.Normed.Operator.Extend

/-! # The discrete inducing action on continuous sections and its completion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy.RationalPullback Langlands.Analysis

/-- The absolute integral of a product is bounded by the product of the two Hilbert norms. -/
private theorem abs_pair_bound {A : Type*} [MeasurableSpace A] {μ₀ : Measure A}
    (w u : Lp ℂ 2 μ₀) {f : A → ℂ} (hu : u =ᵐ[μ₀] f) :
    (∫ x, ‖w x‖ * ‖f x‖ ∂μ₀) ≤ ‖w‖ * ‖u‖ := by
  let a := (Lp.memLp w).norm.toLp _
  let b := (Lp.memLp u).norm.toLp _
  have he : (∫ x, ‖w x‖ * ‖f x‖ ∂μ₀) = inner ℝ b a := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((Lp.memLp w).norm.coeFn_toLp), ((Lp.memLp u).norm.coeFn_toLp), hu]
      with x hw hx hy using by rw [Real.inner_apply, show a x = ‖w x‖ from hw,
        show b x = ‖u x‖ from hx, hy, mul_comm]
  rw [he]
  refine (real_inner_le_norm b a).trans_eq ?_
  rw [mul_comm]
  unfold a b
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w),
    eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def, Lp.norm_def]

/-- Test a pointwise convolution against an arbitrary `L²` class. -/
private theorem pair_convolution {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ₀ : Measure A} [SFinite μ₀] {ν : Measure Y} [SFinite ν]
    {φ : Y → ℂ} (hφ : StronglyMeasurable φ) (hi : Integrable φ ν)
    (f : Y → A → ℂ) (hf : StronglyMeasurable (Function.uncurry f))
    (u : Y → Lp ℂ 2 μ₀) (hu : ∀ y, u y =ᵐ[μ₀] f y) (C : ℝ) (hn : ∀ y, ‖u y‖ = C)
    (v : Lp ℂ 2 μ₀) (hv : v =ᵐ[μ₀] fun x => ∫ y, φ y * f y x ∂ν) (w : Lp ℂ 2 μ₀) :
    (∫ y, conj (φ y) * inner ℂ (u y) w ∂ν) = inner ℂ v w := by
  let J := fun y x => w x * conj (φ y * f y x)
  have hJm : StronglyMeasurable (Function.uncurry J) :=
    ((Lp.stronglyMeasurable w).comp_measurable measurable_snd).mul
      (Complex.continuous_conj.comp_stronglyMeasurable
        ((hφ.comp_measurable measurable_fst).mul hf))
  have hJ : Integrable (Function.uncurry J) (ν.prod μ₀) := by
    rw [integrable_prod_iff hJm.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun y => ?_
      exact (Lp.memLp w).integrable_mul (((Lp.memLp (u y)).ae_eq (hu y)).const_mul (φ y)).star
    · refine (hi.norm.mul_const (‖w‖ * C)).mono' hJm.norm.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hb := abs_pair_bound w (u y) (hu y)
      rw [hn] at hb
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (norm_nonneg (φ y)))
      rw [← integral_const_mul]
      congr 1
      funext x
      simp only [Function.uncurry_apply_pair, J, norm_mul, Complex.norm_conj, mul_left_comm]
  calc
    _ = ∫ y, ∫ x, J y x ∂μ₀ ∂ν := by
      congr 1
      funext y
      rw [L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hu y] with x hx
      simp only [J, RCLike.inner_apply, hx, map_mul, mul_left_comm]
    _ = ∫ x, ∫ y, J y x ∂ν ∂μ₀ := integral_integral_swap hJ
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [RCLike.inner_apply, hx, ← integral_conj, ← integral_const_mul]

namespace InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

local notation "H" => AdelicGroupPoints F G
local notation "V" => Lp ℂ 2 X.measure
local notation "W" => inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc
  X.p X.iU X.l X.μM X.e X.β
local notation "res" => inducedRestriction D.K X.p X.l

private theorem section_of_form {v : H → ℂ} (hv : X.IsForm v) : ∃ h, X.IsSection h v := by
  have hm := inducedRestrictionMemLp F G X.P M X.U X.A X.p X.iU X.l X.a X.r X.hA X.hT X.π
    D.hG X.hUR X.hMul X.hπ D.K X.hK D.rho D.hsmooth D.hcalc D.hmax D.hrho X.μM X.hμM
    X.e X.β X.hβ.1 X.hβ.2.1 X.hβ.2.2.1 v hv
  exact ⟨⟨hm.toLp _, toLp_mem_inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc
    X.p X.iU X.l X.μM X.e X.β hv hm⟩, hv.1.2.1.1, hv.1.1, hv.2.1, hm.coeFn_toLp⟩

set_option maxHeartbeats 800000 in
/-- Only the preservation of forms in the convolution argument is needed here. -/
private theorem convolution_form {v φ : H → ℂ} (hv : X.IsForm v)
    (hφ : IsLeftFiniteTestFunction F G (D.K.comap (ofInfinite F G).toMonoidHom) φ) :
    X.IsForm (fun g => ∫ y, φ y * v (g * y) ∂(Measure.haar : Measure H)) := by
  let : Smooth G.X.hom := D.hG.smooth
  have ha := hv.1
  have hs := ha.2.1
  have hl := X.r.isCompatible.levi
  obtain ⟨L, hL, E, hE, hc⟩ := inducedConvolutionCompactData F G X.P X.p D.K X.hK D.hmax
    φ v hφ hs.1
  have hi : IsLeftInvariantUnder F G (parabolicUnipotentImage F X.p X.iU) v :=
    fun g hg x => ha.1 g (Subgroup.mem_sup_left hg) x
  obtain ⟨J, hJ, hAnn⟩ := inducedConvolutionUniformCenterIdeal F G X.P M X.U X.p X.iU X.l D.hG
    X.r.isCompatible.parabolic X.hUR hl X.hMul D.K X.hK D.hmax D.hsmooth D.hcalc φ v
    hφ.1 hφ.2.1 hs hi ha.2.2.2.1
  have hcov := inducedConvolutionParabolicCovariance F G X.P M X.U X.p X.iU X.l D.K X.hK v φ
    ha.1 hv.2.1 0
  have hsq := inducedConvolutionWeightedSquare F G X.P M X.U X.p X.iU X.l D.K X.hK
    hl.isConnectedReductive X.hUR X.hMul φ v hφ.1 hφ.2.1 hs.1 ha.1 hv.2.1 hv.2.2 0
  have ht := X.hK.continuous_inducedConvolution 0 hφ.1 hφ.2.1 hs.1
  have hp := inducedConvolutionSmoothSlices F G X.P X.p D.K X.hK D.hsmooth D.hmax φ v
    hφ.1 hφ.2.1 hs 0
  have hb := X.hK.hasModerateGrowthFunction_inducedConvolution 0 D.rho hφ.1 hφ.2.1 ha.2.2.2.2
  have h : X.IsForm (X.hK.inducedConvolution 0 φ v) :=
    ⟨⟨hcov.1, ⟨ht, hp, L, hL, (hc 0).1⟩, (hc 0).2.1, ⟨J, hJ, hAnn 0⟩, hb⟩, hcov.2, hsq⟩
  have he : X.hK.inducedConvolution 0 φ v =
      fun g => ∫ y, φ y * v (g * y) ∂(Measure.haar : Measure H) := by
    funext g
    simp [IsIwasawaCompact.inducedConvolution, IsIwasawaCompact.inducedRightTranslate,
      IsIwasawaCompact.parameterTwist, IsIwasawaCompact.heightPower]
  exact he ▸ h

private theorem orbit_data {h : X.Space} {v : H → ℂ} (hs : X.IsSection h v) :
    (h = 0 → v = 0) ∧ ∃ u : H → V, Continuous u ∧ (∀ y, ‖u y‖ = ‖h‖) ∧
      ∀ y, ⇑(u y) =ᵐ[X.measure] res (fun g => v (g * y)) := by
  have hr := hs.2.2.2
  have hm : MemLp (res v) 2 X.measure := (Lp.memLp h.val).ae_eq hr
  obtain ⟨hz, hn, ht, hc⟩ := inducedSectionNorm F G X.P M X.U X.p X.iU X.l X.π D.hG
    X.r.isCompatible.parabolic X.r.isCompatible.levi X.hUR X.hMul X.hπ D.K X.hK X.μM X.hμM
    X.e X.β X.hβ.1 X.hβ.2.1 X.hβ.2.2.1 X.hβ.2.2.2 v hs.1 hs.2.1 hs.2.2.1 hm
  refine ⟨fun he => hz (hr.symm.trans ?_), _, hc, fun y => ?_, fun y => (ht y).coeFn_toLp⟩
  · subst h
    exact Lp.coeFn_zero _ _ _
  · change ‖(ht y).toLp _‖ = ‖h.val‖
    rw [Lp.norm_toLp, hn, Lp.norm_def, eLpNorm_congr_ae hr]

private theorem translate_mem {h : X.Space} {v : H → ℂ} (hv : X.IsForm v)
    (u : H → V) (hc : Continuous u) (hn : ∀ y, ‖u y‖ = ‖h‖)
    (hu : ∀ y, ⇑(u y) =ᵐ[X.measure] res (fun g => v (g * y))) (y : H) :
    u y ∈ W := by
  have : SFinite X.measure := by unfold measure inducedL2Measure; infer_instance
  let f := fun y : H => res (fun g => v (g * y))
  have hf : StronglyMeasurable (Function.uncurry f) := by
    apply stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    · exact fun x => hv.1.2.1.1.comp (continuous_const.mul continuous_id)
    · intro z
      apply Continuous.stronglyMeasurable
      unfold f inducedRestriction
      apply LeftCosetSpace.continuous_out_of_invariant _ (fun (k : D.K) m =>
        v (map F X.P G X.p (map F M X.P X.l m) * (k : H) * z))
      · exact hv.1.2.1.1.comp ((((map F X.P G X.p).continuous.comp
          ((map F M X.P X.l).continuous.comp continuous_snd)).mul
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
      · intro k d hd m
        rw [mul_assoc, mul_assoc, InducedInnerProductIntegrable.form_rational_mul hv.1.1 hd]
  rw [← (W).orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro w hw
  refine eq_zero_of_forall_leftFiniteTestFunction X.hK.isCompact (hc.inner (𝕜 := ℂ) (continuous_const (y := w))) ?_ y
  intro φ hφ
  obtain ⟨b, hb⟩ := X.section_of_form (X.convolution_form hv hφ)
  exact (pair_convolution hφ.1.stronglyMeasurable
    (hφ.1.integrable_of_hasCompactSupport hφ.2.1) f hf u hu ‖h‖ hn b.val hb.2.2.2 w).trans
      (Submodule.inner_right_of_mem_orthogonal b.property hw)

private theorem section_add {h k : X.Space} {v w : H → ℂ}
    (hv : X.IsSection h v) (hw : X.IsSection k w) : X.IsSection (h + k) (v + w) := by
  refine ⟨hv.1.add hw.1, fun a ha g => ?_, fun a ha g => ?_,
    (Lp.coeFn_add h.val k.val).trans (hv.2.2.2.add hw.2.2.2)⟩
  · rw [Pi.add_apply, hv.2.1 a ha, hw.2.1 a ha, Pi.add_apply]
  · rw [Pi.add_apply, hv.2.2.1 a ha, hw.2.2.1 a ha, Pi.add_apply, mul_add]

private theorem section_smul {h : X.Space} {v : H → ℂ} (hv : X.IsSection h v) (a : ℂ) :
    X.IsSection (a • h) (a • v) := by
  refine ⟨hv.1.const_smul _, fun b hb g => ?_, fun b hb g => ?_,
    (Lp.coeFn_smul a h.val).trans (hv.2.2.2.const_smul a)⟩
  · rw [Pi.smul_apply, hv.2.1 b hb, Pi.smul_apply]
  · rw [Pi.smul_apply, hv.2.2.1 b hb, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem section_unique {h : X.Space} {v w : H → ℂ}
    (hv : X.IsSection h v) (hw : X.IsSection h w) : v = w := by
  have hs : X.IsSection (h - h) (v - w) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ h, ← neg_one_smul ℂ w]
    exact X.section_add hv (X.section_smul hw (-1))
  exact sub_eq_zero.mp ((X.orbit_data hs).1 (sub_self _))

private theorem dense_of_forms (B : Submodule ℂ X.Space)
    (he : ∀ {v h}, X.IsForm v → X.Represents h v → h ∈ B) : Dense (B : Set X.Space) := by
  let S := {u : V | ∃ v, X.IsForm v ∧ ⇑u =ᵐ[X.measure] res v}
  have hle : Submodule.span ℂ S ≤ B.map (W).subtype := by
    apply Submodule.span_le.mpr
    rintro u ⟨v, hv, hu⟩
    have h : u ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, hu⟩)
    exact ⟨⟨u, h⟩, he hv hu, rfl⟩
  intro h
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hsub : (Submodule.span ℂ S : Set V) ⊆ Subtype.val '' (B : Set X.Space) := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := hle hu
    exact ⟨b, hb, rfl⟩
  exact closure_mono hsub h.property

private theorem section_domain : ∃ B : Submodule ℂ X.Space, Dense (B : Set X.Space) ∧
    ∀ h, h ∈ B ↔ ∃ v, X.IsSection h v := by
  let B : Submodule ℂ X.Space := {
    carrier := {h | ∃ v, X.IsSection h v}
    zero_mem' := ⟨0, continuous_const, fun _ _ _ => rfl,
      fun _ _ _ => (mul_zero _).symm, Lp.coeFn_zero _ _ _⟩
    add_mem' := by
      rintro _ _ ⟨_, hv⟩ ⟨_, hw⟩
      exact ⟨_, X.section_add hv hw⟩
    smul_mem' := by
      rintro a _ ⟨_, hv⟩
      exact ⟨_, X.section_smul hv a⟩ }
  exact ⟨B, X.dense_of_forms B (fun hv hh => ⟨_, hv.1.2.1.1, hv.1.1, hv.2.1, hh⟩),
    fun _ => Iff.rfl⟩

private theorem extend_dense_isometry {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    (B : Submodule ℂ E) (hd : Dense (B : Set E)) (A : B →ₗ[ℂ] E')
    (hn : ∀ b, ‖A b‖ = ‖b.val‖) : ∃ L : E →ₗᵢ[ℂ] E', ∀ b : B, L b.val = A b := by
  have hden : DenseRange B.subtype := hd.denseRange_val
  exact ⟨A.extendOfIsometry hden hn, A.extendOfIsometry_eq hden hn⟩

set_option maxHeartbeats 800000 in
/-- Extend the translated restriction from the full section domain into ambient `L²`. -/
private theorem ambient_isometry (y : H) : ∃ L : X.Space →ₗᵢ[ℂ] V,
    ∀ {h v}, X.IsSection h v → ⇑(L h) =ᵐ[X.measure] res (fun g => v (g * y)) := by
  obtain ⟨B, hd, hB⟩ := X.section_domain
  choose v hv using fun b : B => (hB b.val).mp b.property
  choose u hc hn hu using fun b : B => (X.orbit_data (hv b)).2
  let A : B →ₗ[ℂ] V := {
    toFun := fun b => u b y
    map_add' := by
      intro b c
      have he : v (b + c) = v b + v c := X.section_unique (hv (b + c)) (X.section_add (hv b) (hv c))
      apply Lp.ext
      refine (hu (b + c) y).trans (Filter.EventuallyEq.symm ?_)
      rw [he]
      exact (Lp.coeFn_add _ _).trans ((hu b y).add (hu c y))
    map_smul' := by
      intro a b
      have he : v (a • b) = a • v b := X.section_unique (hv (a • b)) (X.section_smul (hv b) a)
      apply Lp.ext
      refine (hu (a • b) y).trans (Filter.EventuallyEq.symm ?_)
      rw [he]
      exact (Lp.coeFn_smul a _).trans ((hu b y).const_smul a) }
  obtain ⟨L, hL⟩ := extend_dense_isometry B hd A (fun b => hn b y)
  refine ⟨L, ?_⟩
  intro h v' hs
  let b : B := ⟨h, (hB h).mpr ⟨v', hs⟩⟩
  have he : L h = u b y := hL b
  rw [he, ← X.section_unique (hv b) hs]
  exact hu b y

set_option maxHeartbeats 800000 in
/-- The extension takes values in the discrete space since it does so on the generators. -/
private theorem translation_isometry (y : H) : ∃ T : X.Space →ₗᵢ[ℂ] X.Space,
    ∀ {h v}, X.IsSection h v → X.Represents (T h) (fun g => v (g * y)) := by
  obtain ⟨L, hL⟩ := X.ambient_isometry y
  have hmem : ∀ h, L h ∈ W := by
    have hd' : Dense ((W).comap L.toLinearMap : Set X.Space) := by
      apply X.dense_of_forms
      intro v' h hf hr
      have hs : X.IsSection h v' := ⟨hf.1.2.1.1, hf.1.1, hf.2.1, hr⟩
      obtain ⟨t, ht, ht', hte⟩ := (X.orbit_data hs).2
      change L h ∈ W
      rw [show L h = t y from Lp.ext ((hL hs).trans (hte y).symm)]
      exact X.translate_mem hf t ht ht' hte y
    have hcl : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
    exact fun h => (hcl.preimage L.continuous).closure_subset (hd' h)
  let T : X.Space →ₗᵢ[ℂ] X.Space := {
    toLinearMap := LinearMap.codRestrict W L.toLinearMap hmem
    norm_map' := fun h => L.norm_map h }
  exact ⟨T, fun hs => hL hs⟩

private theorem translate_section {h k : X.Space} {v : H → ℂ} (hv : X.IsSection h v) (y : H)
    (hr : X.Represents k (fun g => v (g * y))) : X.IsSection k (fun g => v (g * y)) := by
  refine ⟨hv.1.comp (continuous_id.mul continuous_const), fun a ha g => ?_, fun a ha g => ?_, hr⟩
  · simp only [mul_assoc, hv.2.1 a ha]
  · simp only [mul_assoc, hv.2.2.1 a ha]

private theorem same_vector {h k : X.Space} {v : H → ℂ} (hh : X.Represents h v)
    (hk : X.Represents k v) : h = k := Subtype.ext (Lp.ext (hh.trans hk.symm))

/-- Isometric operators continuous on a dense set of vectors have continuous orbits. -/
private theorem continuous_orbits {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] (U : Y → E →ₗᵢ[ℂ] E) {s : Set E} (hd : Dense s)
    (hc : ∀ x ∈ s, Continuous fun y => U y x) (x : E) : Continuous fun y => U y x := by
  refine Metric.continuous_iff'.mpr fun y ε hε => ?_
  obtain ⟨z, hz, hs⟩ := Metric.dense_iff.mp hd x (ε / 3) (by positivity)
  have hx : dist z x < ε / 3 := hz
  filter_upwards [Metric.continuous_iff'.mp (hc z hs) y (ε / 3) (by positivity)] with t ht
  refine lt_of_le_of_lt (dist_triangle4 (U t x) (U t z) (U y z) (U y x)) ?_
  rw [(U t).dist_map, (U y).dist_map, dist_comm x z]
  linarith

set_option maxHeartbeats 800000 in
private theorem exists_right_action : ∃ ρ, X.IsRightAction ρ := by
  choose T ht using X.translation_isometry
  obtain ⟨B, hd, hB⟩ := X.section_domain
  have hs {h v} (hv : X.IsSection h v) (y : H) : X.IsSection (T y h) (fun g => v (g * y)) :=
    X.translate_section hv y (ht y hv)
  have hone : (T 1).toLinearMap = 1 := by
    suffices e : (fun h => T 1 h) = (fun h => h) from LinearMap.ext (congrFun e)
    refine Continuous.ext_on hd (T 1).continuous continuous_id ?_
    intro h hh
    obtain ⟨v, hv⟩ := (hB h).mp hh
    have hr := ht 1 hv
    simp only [mul_one] at hr
    exact X.same_vector hr hv.2.2.2
  have hmul (y z : H) : (T (y * z)).toLinearMap = (T y).toLinearMap * (T z).toLinearMap := by
    suffices e : (fun h => T (y * z) h) = (fun h => T y (T z h)) from LinearMap.ext (congrFun e)
    refine Continuous.ext_on hd (T (y * z)).continuous ((T y).continuous.comp (T z).continuous) ?_
    intro h hh
    obtain ⟨v, hv⟩ := (hB h).mp hh
    have hr := ht y (hs hv z)
    simp only [mul_assoc] at hr
    exact X.same_vector (ht (y * z) hv) hr
  let ρ : Representation ℂ H X.Space := {
    toFun := fun y => (T y).toLinearMap
    map_one' := hone
    map_mul' := hmul }
  refine ⟨ρ, fun y h => (T y).norm_map h, continuous_orbits T hd ?_, ?_⟩
  · intro h hh
    obtain ⟨v, hv⟩ := (hB h).mp hh
    obtain ⟨u, hu, _, he⟩ := (X.orbit_data hv).2
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact hu.congr fun y => Lp.ext ((he y).trans (ht y hv).symm)
  · intro v h hv hr y
    exact ht y ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hr⟩

/-- Every right action in the statement agrees with translation on all continuous sections. -/
private theorem right_on_sections {ρ : Representation ℂ H X.Space} (hr : X.IsRightAction ρ)
    {h v} (hv : X.IsSection h v) (y : H) : X.IsSection (ρ y h) (fun g => v (g * y)) := by
  obtain ⟨T, ht⟩ := X.translation_isometry y
  have hd : Dense ((ρ y).eqLocus T.toLinearMap : Set X.Space) := by
    apply X.dense_of_forms
    intro w k hw hk
    exact X.same_vector (hr.translate hw hk y) (ht ⟨hw.1.2.1.1, hw.1.1, hw.2.1, hk⟩)
  have he : ⇑(ρ y) = ⇑T :=
    Continuous.ext_on hd (continuous_of_norm_eq ρ hr.norm y) T.continuous (fun _ hh => hh)
  rw [congrFun he h]
  exact X.translate_section hv y (ht hv)

set_option maxHeartbeats 800000 in
/-- Multiply the unique section of each vector in the domain by the character. -/
private theorem section_model {ρ : Representation ℂ H X.Space} (hr : X.IsRightAction ρ)
    (ξ : H →* Circle) (Γ : Subgroup H) (hΓ : Γ = parabolicQuotientSubgroup F X.p X.iU X.l)
    (hξ : ∀ x ∈ Γ, ξ x = 1) : ∃ R : Realization (characterTwist ρ ξ) Γ, X.IsSectionModel ξ R := by
  subst Γ
  let Γ := parabolicQuotientSubgroup F X.p X.iU X.l
  obtain ⟨B, hd, hB⟩ := X.section_domain
  choose v hv using fun b : B => (hB b.val).mp b.property
  have hs (y : H) (b : B) : X.IsSection (characterTwist ρ ξ y b.val)
      ((ξ y : ℂ) • fun g => v b (g * y)) :=
    X.section_smul (X.right_on_sections hr (hv b) y) (ξ y : ℂ)
  have hi : ∀ y h, h ∈ B → characterTwist ρ ξ y h ∈ B :=
    fun y h hh => (hB _).mpr ⟨_, hs y ⟨h, hh⟩⟩
  let E : B →ₗ[ℂ] Functions Γ := {
    toFun := fun b => ⟨fun g => (ξ g : ℂ) * v b g, by
      intro a g
      change (ξ (a.val * g) : ℂ) * v b (a.val * g) = (ξ g : ℂ) * v b g
      rw [map_mul, hξ _ a.property, one_mul, (hv b).2.1 _ a.property]⟩
    map_add' := by
      intro b c
      have he := X.section_unique (hv (b + c)) (X.section_add (hv b) (hv c))
      apply Subtype.ext
      funext g
      change (ξ g : ℂ) * v (b + c) g = (ξ g : ℂ) * v b g + (ξ g : ℂ) * v c g
      rw [he, Pi.add_apply, mul_add]
    map_smul' := by
      intro a b
      have he := X.section_unique (hv (a • b)) (X.section_smul (hv b) a)
      apply Subtype.ext
      funext g
      change (ξ g : ℂ) * v (a • b) g = a * ((ξ g : ℂ) * v b g)
      rw [he, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have eq_eval (b : B) (g : H) : (E b).val g = (ξ g : ℂ) * v b g := rfl
  have cancel (b : B) (w : H → ℂ) (he : (E b).val = fun g => (ξ g : ℂ) * w g) : v b = w := by
    funext g
    exact mul_left_cancel₀ (Circle.coe_ne_zero (ξ g)) (congrFun he g)
  have hinj : Function.Injective E := by
    intro b c he
    have hvc : v b = v c := cancel b (v c) (congrArg Subtype.val he)
    apply Subtype.ext
    apply X.same_vector (hv b).2.2.2
    rw [hvc]
    exact (hv c).2.2.2
  have heq (y : H) (b : B) : E ⟨_, hi y b.val b.property⟩ = rightAction Γ y (E b) := by
    let t : B := ⟨_, hi y b.val b.property⟩
    have he := X.section_unique (hv t) (hs y b)
    apply Subtype.ext
    funext g
    change (E t).val g = (E b).val (g * y)
    rw [eq_eval, eq_eval, he, Pi.smul_apply, smul_eq_mul, map_mul, Circle.coe_mul, mul_assoc]
  let R : Realization (characterTwist ρ ξ) Γ := ⟨B, hd, hi, E, hinj, heq⟩
  refine ⟨R, rfl, ?_, ?_⟩
  · intro h w
    constructor
    · rintro ⟨b, rfl, he⟩
      rw [← cancel b w he]
      exact hv b
    · intro hw
      let b : B := ⟨h, (hB h).mpr ⟨w, hw⟩⟩
      refine ⟨b, rfl, ?_⟩
      funext g
      exact (eq_eval b g).trans (by rw [X.section_unique (hv b) hw])
  · intro b a ha g
    let z := map F X.P G X.p (map F M X.P X.l a)
    change (E b).val (z * g) = (ξ z : ℂ) *
      parameterPower F X.P (halfModulusParameter F X.P) (map F M X.P X.l a) * (E b).val g
    have hz : v b (z * g) = _ := (hv b).2.2.1 a ha g
    rw [eq_eval, eq_eval, hz, map_mul, Circle.coe_mul]
    ring

end InducingParabolic

/-- At zero the discrete inducing space carries the continuous isometric action
by positive right translation, with the full character-twisted section graph. -/
theorem inducedRealization : InducedRealizationStatement := by
  intro F _ _ G _ _ _ D M _ _ X
  refine ⟨fun _ hv => X.section_of_form hv, X.exists_right_action, ?_⟩
  intro ρ hr ξ hc Γ hΓ hξ
  have ht (h : X.Space) : Continuous fun y => characterTwist ρ ξ y h :=
    (continuous_subtype_val.comp hc).smul (hr.continuous h)
  have : SecondCountableTopologyEither (AdelicGroupPoints F G) X.Space := ⟨Or.inl inferInstance⟩
  exact ⟨X.section_model hr ξ Γ hΓ hξ, norm_characterTwist hr.norm ξ, ht,
    fun ν h => (ht h).aestronglyMeasurable⟩

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
