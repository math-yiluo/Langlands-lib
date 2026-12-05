import Langlands.TraceFormula.WeightedPositivity
import Langlands.TraceFormula.CyclicAdelicConvolution
import Langlands.TraceFormula.CyclicAdelicSpectralConditions
import Langlands.Global.ArchimedeanNormalizedKernelProof

/-!
# Helpers for the weighted global test on `GL_n`

Archimedean convolutions of nonnegative kernels on `GL_n(K_∞)` (`archConvolution`) and their
positivity and support; the convolution of the pullbacks of `α ⊗ 1_{K'}` and `α' ⊗ b` to the
group-scheme adelic points (`convolution_adelicTestTensor_eq`); nonnegative archimedean kernels
positive at a point with support in a prescribed neighbourhood
(`exists_nonneg_kernel_pos_subset`); the local components of a character of the norm-one group
coming from a character of `G(𝔸_K)` trivial on the positive central points
(`localWeight_eq_comp_ofPlace`); and the splitting of a tensor test into two local factors and
an exterior function (`archimedeanFiniteTensor_eq_twoPlaceTensor`). See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NumberField CompactlySupported Pointwise

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration HarmonicAnalysis

universe u

section Character

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)

omit [LocallyOfFiniteType G.X.hom] in
/-- For a character `ω` of `G(𝔸_K)` trivial on the positive central points, the local
component at `v` of its restriction to the norm-one group is `ω` on the local group. -/
theorem localWeight_eq_comp_ofPlace (v : Langlands.Global.FinitePlace K)
    (ω : AdelicGroupPoints K G →* Circle)
    (hω : ∀ g ∈ positiveRationalSubgroup K G T i, ω g = 1) :
    localWeight K G T i hi I e hc v (ω.comp (normOneSubgroup K G).subtype) =
      ω.comp (ofPlace K G (.inr v)) := by
  ext y
  change ((ω (normOneFactor K G T i hi I e (finitePlacePointInclusion K G v y) :
    AdelicGroupPoints K G) : Circle) : ℂ) = ((ω (ofPlace K G (.inr v) y) : Circle) : ℂ)
  have hpos (a : intrinsicSubgroup K T) : ω (positivePointMap K G T i a) = 1 :=
    hω _ (imageSubgroup_le_positiveRationalSubgroup K G T i ⟨a.val, a.property, rfl⟩)
  rw [normOneFactor_val, map_mul, map_inv, hpos, inv_one, one_mul]
  congr 2

end Character

section Kernel

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- A smooth compactly supported archimedean kernel with nonnegative real values, positive at
`g₀`, with support in a prescribed neighbourhood of `g₀`. -/
theorem exists_nonneg_kernel_pos_subset (g₀ : InfiniteAdelicGL K n) (U : Set (InfiniteAdelicGL K n))
    (hU : U ∈ 𝓝 g₀) :
    ∃ a : ArchimedeanGL.SmoothCompactKernel K n,
      (∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n a g)) ∧
        0 < (ArchimedeanGL.kernelToContinuousMap K n a g₀).re ∧
        tsupport (fun g => a.val.val g) ⊆ U := by
  let := ArchimedeanGL.borelMeasurableSpace K n
  have := ArchimedeanGL.borelMeasurableSpace_borelSpace K n
  let U' : Set (InfiniteAdelicGL K n) := (fun z => z * g₀) ⁻¹' U
  have hU' : U' ∈ 𝓝 (1 : InfiniteAdelicGL K n) := by
    have hc : Continuous fun z : InfiniteAdelicGL K n => z * g₀ := continuous_id.mul continuous_const
    apply hc.continuousAt.preimage_mem_nhds
    rw [one_mul]
    exact hU
  obtain ⟨κ, hκs, hnn, hpos, -⟩ := ArchimedeanGL.normalizedCompactKernel K n
    (Measure.haar : Measure (InfiniteAdelicGL K n)) U' hU'
  refine ⟨⟨ArchimedeanGL.smoothRightAction K n g₀⁻¹ κ.val, ?_⟩, fun g => hnn (g * g₀⁻¹), ?_, ?_⟩
  · change HasCompactSupport (fun x => κ.val.val (x * g₀⁻¹))
    exact κ.property.comp_homeomorph (Homeomorph.mulRight g₀⁻¹)
  · change 0 < (κ.val.val (g₀ * g₀⁻¹)).re
    rw [mul_inv_cancel]
    exact hpos
  · intro x hx
    have hsub : tsupport (fun g => κ.val.val (g * g₀⁻¹)) ⊆
        (fun g => g * g₀⁻¹) ⁻¹' tsupport (fun g => κ.val.val g) :=
      closure_minimal (fun g hg => subset_tsupport _ hg)
        ((isClosed_tsupport _).preimage (continuous_id.mul continuous_const))
    have h1 : x * g₀⁻¹ ∈ U' := hκs (hsub hx)
    change x * g₀⁻¹ * g₀ ∈ U at h1
    rwa [inv_mul_cancel_right] at h1

/-- Near `(1, x)`, products stay in a prescribed neighbourhood of `x`. -/
theorem exists_nhds_mul_subset {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (x : G) (U : Set G) (hU : U ∈ 𝓝 x) :
    ∃ V₁ ∈ 𝓝 (1 : G), ∃ V₂ ∈ 𝓝 x, ∀ a ∈ V₁, ∀ b ∈ V₂, a * b ∈ U := by
  have hc : Continuous fun p : G × G => p.1 * p.2 :=
    continuous_fst.mul continuous_snd
  have h : (fun p : G × G => p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), x) := by
    apply hc.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (1 * x)
    rw [one_mul]
    exact hU
  obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := mem_nhds_prod_iff.mp h
  exact ⟨V₁, hV₁, V₂, hV₂, fun a ha b hb => hV (Set.mk_mem_prod ha hb)⟩

end Kernel

section Convolution

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- The Borel σ-algebra on `GL_n(𝔸_K)`. -/
local instance helperAdelicGLMeasurableSpace : MeasurableSpace (AdelicGL K n) := borel _

local instance helperAdelicGLBorelSpace : BorelSpace (AdelicGL K n) := ⟨rfl⟩

local instance helperInfiniteGLMeasurableSpace : MeasurableSpace (InfiniteAdelicGL K n) :=
  ArchimedeanGL.borelMeasurableSpace K n

local instance helperInfiniteGLBorelSpace : BorelSpace (InfiniteAdelicGL K n) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K n

/-- The archimedean convolution `x ↦ ∫ α(z) α'(z⁻¹ x)` for the slice over `K'` of a measure on
`GL_n(𝔸_K)`. -/
def archConvolution (dg : Measure (AdelicGL K n)) (K' : Set (FiniteAdelicGL K n))
    (α α' : ArchimedeanGL.SmoothCompactKernel K n) (x : InfiniteAdelicGL K n) : ℂ :=
  ∫ z, α.val.val z * α'.val.val (z⁻¹ * x) ∂finiteSliceMeasure K n dg K'

theorem isNonnegReal_archConvolution (dg : Measure (AdelicGL K n)) (K' : Set (FiniteAdelicGL K n))
    (α α' : ArchimedeanGL.SmoothCompactKernel K n)
    (hα : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n α g))
    (hα' : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n α' g))
    (x : InfiniteAdelicGL K n) : IsNonnegReal (archConvolution K n dg K' α α' x) := by
  have hF : ∀ z, IsNonnegReal (α.val.val z * α'.val.val (z⁻¹ * x)) :=
    fun z => (hα z).mul (hα' (z⁻¹ * x))
  have hfun : (fun z => α.val.val z * α'.val.val (z⁻¹ * x)) =
      fun z => (((α.val.val z * α'.val.val (z⁻¹ * x)).re : ℝ) : ℂ) := by
    funext z
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact (hF z).2
  unfold archConvolution
  rw [hfun, integral_complex_ofReal]
  exact ⟨by rw [Complex.ofReal_re]; exact integral_nonneg fun z => (hF z).1, Complex.ofReal_im _⟩

theorem archConvolution_re_pos (dg : Measure (AdelicGL K n)) [dg.IsHaarMeasure]
    (K' : OpenSubgroup (FiniteAdelicGL K n)) (hK : IsCompact (K' : Set (FiniteAdelicGL K n)))
    (α α' : ArchimedeanGL.SmoothCompactKernel K n)
    (hα : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n α g))
    (hα' : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n α' g))
    (x₀ : InfiniteAdelicGL K n) (h₁ : 0 < (ArchimedeanGL.kernelToContinuousMap K n α 1).re)
    (h₂ : 0 < (ArchimedeanGL.kernelToContinuousMap K n α' x₀).re) :
    0 < (archConvolution K n dg K' α α' x₀).re := by
  have hF : ∀ z, IsNonnegReal (α.val.val z * α'.val.val (z⁻¹ * x₀)) :=
    fun z => (hα z).mul (hα' (z⁻¹ * x₀))
  rw [archConvolution, integral_re_of_isNonnegReal _ _ hF]
  have := isHaarMeasure_finiteSliceMeasure K n dg K' hK
  have hc₁ : Continuous fun z => α.val.val z :=
    (ArchimedeanGL.kernelToContinuousMap K n α).continuous
  have hc₂ : Continuous fun z => α'.val.val z :=
    (ArchimedeanGL.kernelToContinuousMap K n α').continuous
  have hcont : Continuous fun z : InfiniteAdelicGL K n =>
      (α.val.val z * α'.val.val (z⁻¹ * x₀)).re :=
    Complex.continuous_re.comp (hc₁.mul (hc₂.comp (continuous_inv.mul continuous_const)))
  have hsupp : HasCompactSupport fun z : InfiniteAdelicGL K n =>
      (α.val.val z * α'.val.val (z⁻¹ * x₀)).re := by
    have h : HasCompactSupport fun z : InfiniteAdelicGL K n =>
        α.val.val z * α'.val.val (z⁻¹ * x₀) :=
      HasCompactSupport.mul_right (f := fun z => α.val.val z) α.property
    exact h.comp_left (g := Complex.re) Complex.zero_re
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) hsupp
    (fun z => (hF z).1) ?_
  have h1 : (α.val.val 1 * α'.val.val (1⁻¹ * x₀)).re > 0 := by
    rw [inv_one, one_mul]
    exact IsNonnegReal.mul_pos (hα 1) (hα' x₀) h₁ h₂
  exact h1.ne'

theorem archConvolution_mem_of_ne_zero (dg : Measure (AdelicGL K n))
    (K' : Set (FiniteAdelicGL K n)) (α α' : ArchimedeanGL.SmoothCompactKernel K n)
    (x : InfiniteAdelicGL K n) (hx : archConvolution K n dg K' α α' x ≠ 0) :
    x ∈ tsupport (fun z => α.val.val z) * tsupport (fun z => α'.val.val z) := by
  by_contra h
  apply hx
  unfold archConvolution
  have h0 : (fun z => α.val.val z * α'.val.val (z⁻¹ * x)) = fun _ => 0 := by
    funext z
    by_contra hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    exact h ⟨z, subset_tsupport _ h1, z⁻¹ * x, subset_tsupport _ h2, mul_inv_cancel_left z x⟩
  rw [h0, integral_zero]

theorem archConvolution_continuous_compact (dg : Measure (AdelicGL K n)) [dg.IsHaarMeasure]
    (K' : OpenSubgroup (FiniteAdelicGL K n)) (hK : IsCompact (K' : Set (FiniteAdelicGL K n)))
    (α α' : ArchimedeanGL.SmoothCompactKernel K n) :
    Continuous (archConvolution K n dg K' α α') ∧
      HasCompactSupport (archConvolution K n dg K' α α') := by
  let d := finiteSliceMeasure K n dg K'
  let : d.IsHaarMeasure := isHaarMeasure_finiteSliceMeasure K n dg K' hK
  let a : C_c(InfiniteAdelicGL K n, ℂ) :=
    ⟨ArchimedeanGL.kernelToContinuousMap K n α, α.property⟩
  let a' : C_c(InfiniteAdelicGL K n, ℂ) :=
    ⟨ArchimedeanGL.kernelToContinuousMap K n α', α'.property⟩
  exact ⟨Langlands.Analysis.continuous_convolution_compactlySupported d a a',
    Langlands.Analysis.hasCompactSupport_convolution_compactlySupported d a a'⟩

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- The convolution, for a measure `μG` on the group-scheme adelic points, of the pullbacks of
`α ⊗ 1_{K'}` and `α' ⊗ b`, for `b` left invariant under `K'`, is the pullback of the tensor of
the archimedean convolution and `b`. -/
theorem convolution_adelicTestTensor_eq (μG : Measure (AdelicGroupPoints K GLG))
    (K' : OpenSubgroup (FiniteAdelicGL K n)) (hK : IsCompact (K' : Set (FiniteAdelicGL K n)))
    (b : CompactFiniteGLTest K n) (hKb : ∀ k ∈ K', ∀ x, b.val (k * x) = b.val x)
    (α α' : ArchimedeanGL.SmoothCompactKernel K n) (g : AdelicGroupPoints K GLG) :
    ∫ y, adelicTestTensor K n α (CompactFiniteGLTest.subgroupIndicator K n K' hK)
        (GeneralLinearGroupPoints.adelicHomeomorph K n y) *
      adelicTestTensor K n α' b (GeneralLinearGroupPoints.adelicHomeomorph K n (y⁻¹ * g)) ∂μG =
      archimedeanFiniteTensor K n
        (archConvolution K n (μG.map (GeneralLinearGroupPoints.adelicHomeomorph K n)) K' α α') b
        (GeneralLinearGroupPoints.adelicHomeomorph K n g) := by
  let E := GeneralLinearGroupPoints.adelicHomeomorph K n
  have h1 := Hecke.convolutionIntegral_comp_continuousMulEquiv E μG
    (adelicTestTensor K n α (CompactFiniteGLTest.subgroupIndicator K n K' hK))
    (adelicTestTensor K n α' b) g
  rw [Hecke.convolutionIntegral, Hecke.convolutionIntegral] at h1
  have h2 := CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator K n (μG.map E) K' hK
    b hKb α α' (E g)
  exact h1.trans h2

end Convolution

section TwoPlace

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

private local instance : DecidableEq (Langlands.Global.FinitePlace K) := Classical.decEq _

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _

variable (S : Finset (Langlands.Global.FinitePlace K))
  (F : ∀ v : Langlands.Global.FinitePlace K, SchwartzBruhat (FiniteLocalGL K n v))

/-- The part of the tensor `c ⊗ finiteTest S F` away from two places of `S`. -/
def twoPlaceExterior (c : InfiniteAdelicGL K n → ℂ) (v₀ v₁ : Langlands.Global.FinitePlace K)
    (x : AdelicGroupPoints K GLG) : ℂ :=
  let g := GeneralLinearGroupPoints.adelicHomeomorph K n x
  c (AdelicGL.infinite K n g) *
    ((∏ v ∈ (S.erase v₀).erase v₁, F v (GlobalizationTensor.finiteComponent K n v g)) *
      GlobalizationTensor.awayCharacteristic K n S (GlobalizationTensor.awayComponent K n S g))

/-- The tensor `c ⊗ finiteTest S F` on group-scheme points is the tensor of its two local
factors at `v₀, v₁ ∈ S` and the exterior part. -/
theorem archimedeanFiniteTensor_eq_twoPlaceTensor (c : InfiniteAdelicGL K n → ℂ)
    (v₀ v₁ : Langlands.Global.FinitePlace K) (h0 : v₀ ∈ S) (h1 : v₁ ∈ S) (h01 : v₀ ≠ v₁) :
    (fun x : AdelicGroupPoints K GLG => archimedeanFiniteTensor K n c
        (GlobalizationTensor.finiteTest K n S F) (GeneralLinearGroupPoints.adelicHomeomorph K n x)) =
      twoPlaceTensor K GLG v₀ v₁
        (fun y => F v₀ (localMatrixHomeomorph K n v₀ y))
        (fun y => F v₁ (localMatrixHomeomorph K n v₁ y))
        (twoPlaceExterior K n S F c v₀ v₁) := by
  funext x
  have hc (v : Langlands.Global.FinitePlace K) :
      localMatrixHomeomorph K n v (AdelicGroupPoints.atPlace K GLG (.inr v) x) =
        GlobalizationTensor.finiteComponent K n v (GeneralLinearGroupPoints.adelicHomeomorph K n x) :=
    (GlobalizationTensor.finiteComponent_adelicHomeomorph K n v x).symm
  have h1' : v₁ ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨Ne.symm h01, h1⟩
  have hprod : (∏ v : S, F v (GlobalizationTensor.finiteComponent K n v
        (GeneralLinearGroupPoints.adelicHomeomorph K n x))) =
      F v₀ (GlobalizationTensor.finiteComponent K n v₀ (GeneralLinearGroupPoints.adelicHomeomorph K n x)) *
        (F v₁ (GlobalizationTensor.finiteComponent K n v₁
          (GeneralLinearGroupPoints.adelicHomeomorph K n x)) *
          ∏ v ∈ (S.erase v₀).erase v₁,
            F v (GlobalizationTensor.finiteComponent K n v
              (GeneralLinearGroupPoints.adelicHomeomorph K n x))) := by
    rw [Finset.prod_coe_sort S (fun v => F v (GlobalizationTensor.finiteComponent K n v
        (GeneralLinearGroupPoints.adelicHomeomorph K n x))),
      ← Finset.mul_prod_erase S _ h0, ← Finset.mul_prod_erase _ _ h1']
  have hfin : archimedeanFiniteTensor K n c (GlobalizationTensor.finiteTest K n S F)
      (GeneralLinearGroupPoints.adelicHomeomorph K n x) =
      c (AdelicGL.infinite K n (GeneralLinearGroupPoints.adelicHomeomorph K n x)) *
        ((∏ v : S, F v (GlobalizationTensor.finiteComponent K n v
          (GeneralLinearGroupPoints.adelicHomeomorph K n x))) *
          GlobalizationTensor.awayCharacteristic K n S
            (GlobalizationTensor.awayComponent K n S (GeneralLinearGroupPoints.adelicHomeomorph K n x))) :=
    rfl
  unfold twoPlaceTensor twoPlaceExterior
  rw [hfin, hprod]
  simp only [hc]
  ring

/-- The exterior part is invariant under right insertion at each of the two places. -/
theorem twoPlaceExterior_mul_finitePlacePointInclusion (c : InfiniteAdelicGL K n → ℂ)
    (v₀ v₁ v : Langlands.Global.FinitePlace K) (hv : v ∈ S) (hv' : v = v₀ ∨ v = v₁)
    (z : AdelicGroupPoints K GLG) (y : PlaceGroupPoints K GLG (.inr v)) :
    twoPlaceExterior K n S F c v₀ v₁ (z * finitePlacePointInclusion K GLG v y) =
      twoPlaceExterior K n S F c v₀ v₁ z := by
  let k : FiniteLocalGL K n v := GroupScheme.GeneralLinear.affinePointsHomeomorph (Fin n)
    (CommRingCat.of K) (placeCompletion K (.inr v)) y
  have hg : GeneralLinearGroupPoints.adelicHomeomorph K n (z * finitePlacePointInclusion K GLG v y) =
      GeneralLinearGroupPoints.adelicHomeomorph K n z * GlobalizationTensor.includeFinite K n v k := by
    rw [map_mul, GlobalizationTensor.finitePlacePointInclusion_eq_ofPlace,
      GlobalizationTensor.adelicHomeomorph_ofPlace]
  have haway : GlobalizationTensor.awayComponent K n S (GlobalizationTensor.includeFinite K n v k) =
      1 := by
    apply RestrictedProduct.ext
    intro w
    have hw : w.val ≠ v := fun he => w.property (he.symm ▸ hv)
    rw [GlobalizationTensor.awayComponent_apply,
      GlobalizationTensor.finiteComponent_includeFinite_of_ne K n hw]
    rfl
  have hmem : v ∉ (S.erase v₀).erase v₁ := by
    simp only [Finset.mem_erase]
    rcases hv' with h | h <;> subst h <;> tauto
  unfold twoPlaceExterior
  simp only [hg, map_mul, GlobalizationTensor.infinite_includeFinite, mul_one, haway]
  congr 2
  apply Finset.prod_congr rfl
  intro w hw
  have hwv : w ≠ v := fun h => hmem (h ▸ hw)
  rw [GlobalizationTensor.finiteComponent_includeFinite_of_ne K n hwv, mul_one]

end TwoPlace

end Langlands.TraceFormula
