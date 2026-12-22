import Langlands.TraceFormula.GeometricKernel.KernelGrowth
import Langlands.TraceFormula.GeometricKernel.KernelGrowthBound
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.Global.AdelicUnipotentConstantTermDifferentiation
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.InfiniteAdelicLeviEnveloping
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.AdelicRationalConjugateCountingAllPointsProof
import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # Growth of right derivatives of restricted twisted rational sums: proof

This module proves `Adelic.KernelGrowthStatement`. Right derivatives are taken under the
central integral (`KernelGrowthProof.central_slices`) and through the locally finite rational
sum (`KernelGrowthProof.twistedSum_slices`), so every derivative of the sum is again a
restricted rational sum of a central average; the counting bound
`Adelic.rationalSum_average_bound` then gives the uniform growth. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Filter MeasureTheory NumberField Set Topology
open scoped CategoryTheory.MonObj Manifold ContDiff ENNReal NumberField

namespace Langlands.TraceFormula.GeometricKernel.Adelic.KernelGrowthProof

open GroupScheme Global AdelicGroupPoints InfiniteAdelicGroupPoints Geometry.Manifold Analysis
  IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A function with smooth infinite slices which is right invariant under an open subgroup
of the finite adelic points is continuous. -/
theorem continuous_of_slices {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {h : A → ℂ}
    (hS : ∀ b : Gf, Continuous (fun y : G∞ => h (pair F G y b)))
    (hR : ∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) : Continuous h := by
  let T := Gf ⧸ L
  let : DiscreteTopology T := QuotientGroup.discreteTopology hL
  let π : Gf → T := QuotientGroup.mk
  have hshift (b : Gf) (y : G∞) : h (pair F G y (π b).out) = h (pair F G y b) := by
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (s := L) b
    rw [show (π b).out = b * l.val from hl]
    simpa only [ofFinite_eq_pair, pair_mul, mul_one] using hR l.val l.property (pair F G y b)
  apply continuous_iff_continuousAt.mpr
  intro x
  have hloc : ∀ᶠ t : A in 𝓝 x, π (finite F G t) = π (finite F G x) :=
    ((QuotientGroup.continuous_mk.comp (finite F G).continuous).tendsto x).eventually
      ((_root_.isOpen_discrete ({π (finite F G x)} : Set T)).mem_nhds (mem_singleton _))
  have hEq : h =ᶠ[𝓝 x] fun t => h (pair F G (infinite F G t) (finite F G x)) := by
    filter_upwards [hloc] with t ht
    conv_lhs => rw [← pair_projections F G t]
    rw [← hshift (finite F G t), ht, hshift]
  exact (((hS (finite F G x)).comp (infinite F G).continuous).continuousAt).congr hEq.symm

/-- The right-orbit derivative only depends on the germ of the function. -/
theorem directional_congr (X : smoothModel F d) {h₁ h₂ : A → ℂ} {g : A}
    (hEq : h₁ =ᶠ[𝓝 g] h₂) :
    adelicDirectionalValue hs X h₁ g = adelicDirectionalValue hs X h₂ g := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  have hc : Continuous (fun t : G∞ => g * ofInfinite F G t) :=
    continuous_const.mul (ofInfinite F G).continuous
  have ht : Tendsto (fun t : G∞ => g * ofInfinite F G t) (𝓝 1) (𝓝 g) := by
    have h1 := hc.tendsto 1
    simp only [map_one, mul_one] at h1
    exact h1
  have hE : (fun t : G∞ => h₁ (g * ofInfinite F G t)) =ᶠ[𝓝 1]
      (fun t : G∞ => h₂ (g * ofInfinite F G t)) := ht.eventually hEq
  unfold adelicDirectionalValue mvfderiv
  rw [hE.mfderiv_eq]
  rfl

/-- The right-orbit derivative vanishes off the closed support. -/
theorem support_directional_subset (X : smoothModel F d) (h : A → ℂ) :
    Function.support (adelicDirectionalValue hs X h) ⊆ tsupport h := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro g hg
  by_contra hng
  apply hg
  have hz : h =ᶠ[𝓝 g] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hng
  rw [directional_congr hs X hz]
  unfold adelicDirectionalValue
  simp only [mvfderiv_const, zero_apply]

/-- Right derivatives preserve smooth slices and right invariance. -/
theorem directional_slices (X : smoothModel F d) {L : Subgroup Gf} {h : A → ℂ} :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => h (pair F G y b))) →
    (∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) →
    (∀ b : Gf, ContMDiff I∞ IC ∞
        (fun y : G∞ => adelicDirectionalValue hs X h (pair F G y b))) ∧
      ∀ l ∈ L, ∀ x, adelicDirectionalValue hs X h (x * ofFinite F G l) =
        adelicDirectionalValue hs X h x := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  intro hS hR
  refine ⟨fun b => ?_, fun l hl x => ?_⟩
  · simp only [adelicDirectionalValue_pair]
    exact contMDiff_groupDirectionalValue I∞ X (hS b)
  · unfold adelicDirectionalValue
    apply congrArg (fun w : G∞ → ℂ => mvfderiv I∞ w 1 X)
    funext t
    rw [mul_assoc, ← (factors_commute F G t l).eq, ← mul_assoc, hR l hl]

/-- Local equality of functions on the infinite points gives equal scalar derivatives. -/
theorem mvfderiv_congr {f₁ f₂ : G∞ → ℂ} {x : G∞} (hEq : f₁ =ᶠ[𝓝 x] f₂) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    mvfderiv I∞ f₁ x = mvfderiv I∞ f₂ x := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  unfold mvfderiv
  rw [hEq.mfderiv_eq]
  rfl

section Twist

variable (θ : G ≅ G)

local notation "θA" => adelicPointsIso F θ
local notation "θ∞" => G.affinePointsTarget θ.hom (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "θf" => G.affinePointsTarget θ.hom (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))

/-- The adelic point map of `θ` acts separately on the two factors. -/
theorem theta_pair (a : G∞) (b : Gf) : θA (pair F G a b) = pair F G (θ∞ a) (θf b) := by
  rw [adelicPointsIso_apply]
  exact Automorphic.GroupSchemeFunctions.map_pair θ.hom a b

/-- On infinite points, the adelic point map of `θ` is its infinite part. -/
theorem theta_ofInfinite (t : G∞) : θA (ofInfinite F G t) = ofInfinite F G (θ∞ t) := by
  rw [ofInfinite_eq_pair, theta_pair, map_one, ofInfinite_eq_pair]

/-- On finite points, the adelic point map of `θ` is its finite part. -/
theorem theta_ofFinite (l : Gf) : θA (ofFinite F G l) = ofFinite F G (θf l) := by
  rw [ofFinite_eq_pair, theta_pair, map_one, ofFinite_eq_pair]

/-- The finite part of `θ` is continuous. -/
theorem continuous_thetaFinite : Continuous θf := by
  have he : (θf : Gf → Gf) = fun l => finite F G (θA (ofFinite F G l)) :=
    funext fun l => by rw [theta_ofFinite, finite_ofFinite]
  rw [he]
  exact (finite F G).continuous.comp ((adelicPointsIso F θ).continuous.comp
    (ofFinite F G).continuous)

/-- Twisting by `θ` and translating on the left keeps infinite slices smooth. -/
theorem theta_slices {k : A → ℂ} (u : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => k (pair F G y b))) →
    ∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => k (u * θA (pair F G y b))) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  intro hk b
  have hθ := InfiniteAdelicGroupPoints.contMDiff_affinePointsTarget F hs hs θ.hom
  have he : (fun y : G∞ => k (u * θA (pair F G y b))) =
      fun y => k (pair F G (infinite F G u * θ∞ y) (finite F G u * θf b)) := by
    funext y
    rw [theta_pair]
    conv_lhs => rw [← pair_projections F G u]
    rw [AdelicGroupPoints.pair_mul]
  rw [he]
  exact (hk _).comp (contMDiff_const.mul hθ)

/-- Chain rule for right derivatives through the infinite part of `θ`. -/
theorem directional_theta (X : smoothModel F d) {k : A → ℂ} (u y : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => k (pair F G y b))) →
    adelicDirectionalValue hs X (fun y => k (u * θA y)) y =
      adelicDirectionalValue hs (mfderiv I∞ I∞ θ∞ 1 X) k (u * θA y) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  intro hk
  have hθ := InfiniteAdelicGroupPoints.contMDiff_affinePointsTarget F hs hs θ.hom
  set g := u * θA y with hg
  let φ : G∞ → ℂ := fun s => k (g * ofInfinite F G s)
  have hφ : ContMDiff I∞ IC ∞ φ := by
    have he : φ = fun s => k (pair F G (infinite F G g * s) (finite F G g)) := by
      funext s
      change k (g * ofInfinite F G s) = _
      conv_lhs => rw [← pair_projections F G g]
      rw [ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
    rw [he]
    exact (hk _).comp (contMDiff_const.mul contMDiff_id)
  have h1 : adelicDirectionalValue hs X (fun y => k (u * θA y)) y =
      groupDirectionalValue I∞ X (fun t => φ (θ∞ t)) 1 := by
    unfold adelicDirectionalValue groupDirectionalValue
    apply congrArg (fun w : G∞ → ℂ => mvfderiv I∞ w 1 X)
    funext t
    change k (u * θA (y * ofInfinite F G t)) = k (g * ofInfinite F G (θ∞ (1 * t)))
    rw [one_mul, map_mul, theta_ofInfinite, ← mul_assoc]
  rw [h1, groupDirectionalValue_comp_hom I∞ I∞ θ∞ hθ X hφ 1, map_one]
  change mvfderiv I∞ (fun s => φ (1 * s)) 1 _ =
    mvfderiv I∞ (fun t => k (g * ofInfinite F G t)) 1 _
  simp only [one_mul]
  rfl

end Twist

section Central

variable [LocallyOfFiniteType G.X.hom]

local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G

/-- The central average of a right-invariant function is right invariant. -/
theorem central_rightInvariant (dz : Measure Z) {L : Subgroup Gf} {h : A → ℂ}
    (hR : ∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) :
    ∀ l ∈ L, ∀ x, centralAverage Z dz h (x * ofFinite F G l) = centralAverage Z dz h x := by
  intro l hl x
  unfold centralAverage
  simp only [← mul_assoc, hR l hl]

/-- Differentiation under the central integral: the central average of a compactly supported
function with smooth slices and an open right level has smooth slices, and right derivatives
commute with the average. -/
theorem central_slices (hG : IsConnectedReductive G) {L : Subgroup Gf}
    (hL : IsOpen (L : Set Gf)) {C : Set A} (hC : IsCompact C) {h : A → ℂ} :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => h (pair F G y b))) →
    (∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) →
    Function.support h ⊆ C →
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ =>
        centralAverage Z (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) h
          (pair F G y b))) ∧
      ∀ (X : smoothModel F d) (g : A),
        adelicDirectionalValue hs X
            (centralAverage Z (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) h) g =
          centralAverage Z (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG)
            (adelicDirectionalValue hs X h) g := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  let (v : NumberField.InfinitePlace F) : FiniteDimensional ℝ v.Completion := inferInstance
  intro hS hR hsupp
  set dz := RestrictionSplitCentre.positiveCentreHaarMeasure F G hG with hdz
  have hCc : IsClosed C := hC.isClosed
  have hDsupp (X : smoothModel F d) : Function.support (adelicDirectionalValue hs X h) ⊆ C :=
    (support_directional_subset hs X h).trans (closure_minimal hsupp hCc)
  let T := Gf ⧸ L
  let W := Fin 0 → ℝ
  let : DiscreteTopology T := QuotientGroup.discreteTopology hL
  let : ChartedSpace W T := ChartedSpace.ofDiscreteTopology
  let : IsManifold 𝓘(ℝ, W) ∞ T := IsManifold.of_discreteTopology ∞
  let : ChartedSpace (smoothModel F d × W) (G∞ × T) := prodChartedSpace _ _ _ _
  let : IsManifold 𝓘(ℝ, smoothModel F d × W) ∞ (G∞ × T) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := I∞) (I' := 𝓘(ℝ, W)) G∞ T
  let π : Gf → T := QuotientGroup.mk
  let fS (c : Gf) (y : G∞) := h (pair F G y c)
  have hfS_shift (c : Gf) : fS (π c).out = fS c := by
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (s := L) c
    funext y
    change h (pair F G y (π c).out) = h (pair F G y c)
    rw [show (π c).out = c * l.val from hl]
    simpa only [ofFinite_eq_pair, pair_mul, mul_one] using hR l.val l.property (pair F G y c)
  let k (p : G∞ × (G∞ × T)) : ℂ := fS p.2.2.out (p.2.1 * p.1)
  have hk : ContMDiff (ModelWithCorners.prod I∞ 𝓘(ℝ, smoothModel F d × W)) IC ∞ k := by
    rw [modelWithCornersSelf_prod]
    intro p
    have hk' := (hS p.2.2.out).comp
      ((contMDiff_fst.comp contMDiff_snd).mul contMDiff_fst :
        ContMDiff (ModelWithCorners.prod I∞ (ModelWithCorners.prod I∞ 𝓘(ℝ, W))) I∞ ∞
          (fun r : G∞ × (G∞ × T) => r.2.1 * r.1))
    apply (hk' p).congr_of_eventuallyEq
    have hc : Continuous (fun r : G∞ × (G∞ × T) => r.2.2) := continuous_snd.comp continuous_snd
    have hp : ({p.2.2} : Set T) ∈ 𝓝 p.2.2 :=
      (_root_.isOpen_discrete _).mem_nhds (mem_singleton _)
    filter_upwards [(hc.tendsto p).eventually hp] with r hr
    change r.2.2 = p.2.2 at hr
    change fS r.2.2.out (r.2.1 * r.1) = fS p.2.2.out (r.2.1 * r.1)
    rw [hr]
  have hloc (a₀ : G∞) (b : Gf) : ∃ B : Set Z, IsCompact B ∧ ∀ᶠ a in 𝓝 a₀, ∀ z : Z, z ∉ B →
      ∀ w : A → ℂ, Function.support w ⊆ C → w (z.val * pair F G a b) = 0 := by
    obtain ⟨E, hE, hEn⟩ := exists_compact_mem_nhds (pair F G a₀ b)
    obtain ⟨B, hB, hBmem⟩ := CentralAverageProof.compact_multipliers hC E hE
    refine ⟨B, hB, ?_⟩
    have hc : Continuous (fun a : G∞ => pair F G a b) := by
      have h2 : (fun a : G∞ => pair F G a b) = fun a => ofInfinite F G a * ofFinite F G b :=
        funext fun a => by
          rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
      rw [h2]
      exact (ofInfinite F G).continuous.mul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds hEn] with a ha z hz w hw
    by_contra hne
    exact hz (hBmem _ ha z (hw hne))
  have key (b : Gf) (a₀ : G∞) :
      ContMDiffAt I∞ IC ∞ (fun y => centralAverage Z dz h (pair F G y b)) a₀ ∧
        ∀ X : smoothModel F d,
          groupDirectionalValue I∞ X (fun y => centralAverage Z dz h (pair F G y b)) a₀ =
            centralAverage Z dz (adelicDirectionalValue hs X h) (pair F G a₀ b) := by
    obtain ⟨B, hB, hev⟩ := hloc a₀ b
    have hBm : MeasurableSet B := hB.isClosed.measurableSet
    let : CompactSpace B := isCompact_iff_compactSpace.mp hB
    let μB : Measure B := dz.comap Subtype.val
    have : IsFiniteMeasure μB := ⟨by
      change dz.comap Subtype.val univ < ⊤
      rw [(MeasurableEmbedding.subtype_coe hBm).comap_apply, image_univ, Subtype.range_coe]
      exact hB.measure_lt_top⟩
    have hI (w : A → ℂ) (a : G∞) (ha : ∀ z : Z, z ∉ B → w (z.val * pair F G a b) = 0) :
        centralAverage Z dz w (pair F G a b) = ∫ z : B, w (z.val.val * pair F G a b) ∂μB := by
      unfold centralAverage
      rw [integral_subtype_comap hBm (fun z : Z => w (z.val * pair F G a b)),
        setIntegral_eq_integral_of_forall_compl_eq_zero ha]
    let e : C(B, G∞ × T) := ⟨fun z => (infinite F G z.val.val, π (finite F G z.val.val * b)), by
      have ht : Continuous (fun z : B => z.val.val) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact ((infinite F G).continuous.comp ht).prodMk
        (QuotientGroup.continuous_mk.comp (((finite F G).continuous.comp ht).mul
          continuous_const))⟩
    have hker (a : G∞) (z : B) : k (a, e z) = h (z.val.val * pair F G a b) := by
      change fS (π (finite F G z.val.val * b)).out (infinite F G z.val.val * a) = _
      rw [hfS_shift]
      change h (pair F G (infinite F G z.val.val * a) (finite F G z.val.val * b)) = _
      apply congrArg h
      apply (split F G).injective
      simp only [split_apply, map_mul, infinite_pair, finite_pair]
      rfl
    let ka (p : G∞ × (G∞ × T)) := k (a₀ * p.1, p.2)
    have hka : ContMDiff (ModelWithCorners.prod I∞ 𝓘(ℝ, smoothModel F d × W)) IC ∞ ka :=
      hk.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
    have hres := compactManifoldVectorIntegral B (smoothModel F d) G∞
      (smoothModel F d × W) (G∞ × T) ℂ μB 1 e k hk
    have hresa := compactManifoldVectorIntegral B (smoothModel F d) G∞
      (smoothModel F d × W) (G∞ × T) ℂ μB 1 e ka hka
    have hEq : (fun y => centralAverage Z dz h (pair F G y b)) =ᶠ[𝓝 a₀]
        fun y => ∫ z : B, (1 : C(B, ℂ)) z • k (y, e z) ∂μB := by
      filter_upwards [hev] with a ha
      rw [hI h a (fun z hz => ha z hz h hsupp)]
      simp only [ContinuousMap.one_apply, one_smul, hker]
    refine ⟨(hres.2.1 a₀).congr_of_eventuallyEq hEq, fun X => ?_⟩
    have hEq' : (fun t => centralAverage Z dz h (pair F G (a₀ * t) b)) =ᶠ[𝓝 1]
        fun t => ∫ z : B, (1 : C(B, ℂ)) z • ka (t, e z) ∂μB := by
      have hc : Tendsto (fun t : G∞ => a₀ * t) (𝓝 1) (𝓝 a₀) :=
        (continuous_const.mul continuous_id).tendsto' 1 a₀ (mul_one a₀)
      exact hc.eventually hEq
    change mvfderiv I∞ (fun t => centralAverage Z dz h (pair F G (a₀ * t) b)) 1 X = _
    rw [mvfderiv_congr hs hEq']
    change (mfderiv I∞ IC (fun t => ∫ z : B, (1 : C(B, ℂ)) z • ka (t, e z) ∂μB) 1 X : ℂ) = _
    refine (hresa.2.2.2 1 X).trans ?_
    rw [hI _ a₀ (fun z hz => hev.self_of_nhds z hz _ (hDsupp X))]
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro z
    simp only [ContinuousMap.one_apply, one_smul]
    have hz : (fun t : G∞ => ka (t, e z)) = (fun t => h (z.val.val * pair F G (a₀ * t) b)) :=
      funext fun t => hker (a₀ * t) z
    rw [hz]
    change (mfderiv I∞ IC (fun t => h (z.val.val * pair F G (a₀ * t) b)) 1 X : ℂ) =
      adelicDirectionalValue hs X h (z.val.val * pair F G a₀ b)
    unfold adelicDirectionalValue
    apply congrArg (fun w : G∞ → ℂ => mfderiv I∞ IC w 1 X)
    funext t
    rw [mul_assoc, ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  refine ⟨fun b a₀ => (key b a₀).1, fun X g => ?_⟩
  rw [← pair_projections F G g, adelicDirectionalValue_pair]
  exact (key _ _).2 X

end Central

/-- The right orbit of a function with smooth infinite slices is smooth. -/
theorem orbit_smooth {φ : A → ℂ} (y : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun a : G∞ => φ (pair F G a b))) →
    ContMDiff I∞ IC ∞ (fun t : G∞ => φ (y * ofInfinite F G t)) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  intro hφ
  have he : (fun t : G∞ => φ (y * ofInfinite F G t)) =
      fun t => φ (pair F G (infinite F G y * t) (finite F G y)) := by
    funext t
    conv_lhs => rw [← pair_projections F G y]
    rw [ofInfinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one]
  rw [he]
  exact (hφ _).comp (contMDiff_const.mul contMDiff_id)

/-- Right derivatives are additive on functions with smooth right orbits. -/
theorem directional_add (X : smoothModel F d) (φ₁ φ₂ : A → ℂ) (y : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    ContMDiff I∞ IC ∞ (fun t : G∞ => φ₁ (y * ofInfinite F G t)) →
    ContMDiff I∞ IC ∞ (fun t : G∞ => φ₂ (y * ofInfinite F G t)) →
    adelicDirectionalValue hs X (fun g => φ₁ g + φ₂ g) y =
      adelicDirectionalValue hs X φ₁ y + adelicDirectionalValue hs X φ₂ y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro h₁ h₂
  unfold adelicDirectionalValue
  change mvfderiv I∞ ((fun t => φ₁ (y * ofInfinite F G t)) +
    (fun t => φ₂ (y * ofInfinite F G t))) 1 X = _
  exact congrArg (fun D : TangentSpace I∞ (1 : G∞) →L[ℝ] ℂ => D X)
    (mvfderiv_add (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)))

/-- Right derivatives commute with finite sums of functions with smooth right orbits. -/
theorem directional_sum (X : smoothModel F d) {J : Type} (S : Finset J) (φ : J → A → ℂ)
    (y : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ i ∈ S, ContMDiff I∞ IC ∞ (fun t : G∞ => φ i (y * ofInfinite F G t))) →
    adelicDirectionalValue hs X (fun g => ∑ i ∈ S, φ i g) y =
      ∑ i ∈ S, adelicDirectionalValue hs X (φ i) y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    unfold adelicDirectionalValue
    simp only [mvfderiv_const, zero_apply]
  | insert a S ha ih =>
    intro hφ
    rw [Finset.sum_insert ha, ← ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi))]
    simp only [Finset.sum_insert ha]
    exact directional_add hs X (φ a) (fun g => ∑ i ∈ S, φ i g) y
      (hφ a (Finset.mem_insert_self a S))
      (ContMDiff.sum fun i hi => hφ i (Finset.mem_insert_of_mem hi))

section Sum

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (θ : G ≅ G)

local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "θA" => adelicPointsIso F θ
local notation "θ∞" => G.affinePointsTarget θ.hom (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "θf" => G.affinePointsTarget θ.hom (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))

/-- The restricted twisted rational sum of the central average of `h`, as a function of the
second variable. -/
def twistedSum (h : A → ℂ) (s : Set A) (x y : A) : ℂ :=
  ∑' p : Γ, s.indicator
    (fun δ => centralAverage Z (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) h
      (x⁻¹ * δ * θA y)) p.val

/-- Near any point, the twisted sum of every function supported in a fixed compact set is a
sum over one finite set of rational points. -/
theorem twistedSum_local {C : Set A} (hC : IsCompact C) (s : Set A) (x y₀ : A) :
    ∃ S : Finset Γ, ∀ᶠ y in 𝓝 y₀, ∀ w : A → ℂ, Function.support w ⊆ C →
      twistedSum hG θ w s x y = ∑ p ∈ S, s.indicator
        (fun δ => centralAverage Z (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) w
          (x⁻¹ * δ * θA y)) p.val := by
  obtain ⟨E, hE, hEn⟩ := exists_compact_mem_nhds y₀
  obtain ⟨S, hS⟩ := CentralAverageProof.finite_indices hG hC (adelicPointsIso F θ) {x} E
    isCompact_singleton hE
  refine ⟨S, ?_⟩
  filter_upwards [hEn] with y hy w hw
  unfold twistedSum
  apply tsum_eq_sum
  intro p hp
  apply Set.indicator_apply_eq_zero.mpr
  intro _
  by_contra hne
  change centralAverage _ _ w _ ≠ 0 at hne
  unfold centralAverage at hne
  obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hne
  exact hp (hS x (Set.mem_singleton x) y hy p z (hw hz))

/-- The twisted sum of the central average has smooth slices, a common right level, and its
right derivative in the direction `X` is the twisted sum for the derivative of `h` in the
direction `dθ(X)`. -/
theorem twistedSum_slices {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {C : Set A}
    (hC : IsCompact C) {h : A → ℂ} (s : Set A) (x : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => h (pair F G y b))) →
    (∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) →
    Function.support h ⊆ C →
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => twistedSum hG θ h s x (pair F G y b))) ∧
      (∀ l ∈ L.comap θf, ∀ y,
        twistedSum hG θ h s x (y * ofFinite F G l) = twistedSum hG θ h s x y) ∧
      ∀ (X : smoothModel F d) (y : A),
        adelicDirectionalValue hs X (twistedSum hG θ h s x) y =
          twistedSum hG θ (adelicDirectionalValue hs (mfderiv I∞ I∞ θ∞ 1 X) h) s x y := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsManifold I∞ ∞ G∞ := smoothIsManifold F G hs
  let := smoothLieGroup F G hs
  intro hS hR hsupp
  set dz := RestrictionSplitCentre.positiveCentreHaarMeasure F G hG with hdz
  have hCc : IsClosed C := hC.isClosed
  have hcen := central_slices hs hG hL hC hS hR hsupp
  have hterm (p : Γ) : ∀ b : Gf, ContMDiff I∞ IC ∞ (fun a : G∞ =>
      s.indicator (fun δ => centralAverage Z dz h (x⁻¹ * δ * θA (pair F G a b))) p.val) := by
    intro b
    by_cases hp : p.val ∈ s
    · simp only [Set.indicator_of_mem hp]
      exact theta_slices hs θ (x⁻¹ * p.val) hcen.1 b
    · simp only [Set.indicator_of_notMem hp]
      exact contMDiff_const
  refine ⟨fun b a₀ => ?_, fun l hl y => ?_, fun X y₀ => ?_⟩
  · obtain ⟨S, hev⟩ := twistedSum_local hG θ hC s x (pair F G a₀ b)
    have hc : Continuous (fun a : G∞ => pair F G a b) := by
      have h2 : (fun a : G∞ => pair F G a b) = fun a => ofInfinite F G a * ofFinite F G b :=
        funext fun a => by
          rw [ofInfinite_eq_pair, ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, one_mul]
      rw [h2]
      exact (ofInfinite F G).continuous.mul continuous_const
    have hev' : (fun a => twistedSum hG θ h s x (pair F G a b)) =ᶠ[𝓝 a₀] fun a =>
        ∑ p ∈ S, s.indicator
          (fun δ => centralAverage Z dz h (x⁻¹ * δ * θA (pair F G a b))) p.val :=
      (Filter.Tendsto.eventually hc.continuousAt hev).mono fun a ha => ha h hsupp
    exact (ContMDiff.sum (fun p _ => hterm p b) a₀).congr_of_eventuallyEq hev'
  · have h1 (δ : A) : centralAverage Z dz h (x⁻¹ * δ * θA (y * ofFinite F G l)) =
        centralAverage Z dz h (x⁻¹ * δ * θA y) := by
      rw [map_mul, theta_ofFinite, ← mul_assoc, central_rightInvariant dz hR (θf l) hl]
    unfold twistedSum
    rw [← hdz]
    simp only [h1]
  · obtain ⟨S, hev⟩ := twistedSum_local hG θ hC s x y₀
    set X' := mfderiv I∞ I∞ θ∞ 1 X with hX'
    have hDsupp : Function.support (adelicDirectionalValue hs X' h) ⊆ C :=
      (support_directional_subset hs X' h).trans (closure_minimal hsupp hCc)
    rw [directional_congr hs X (hev.mono fun y hy => hy h hsupp), hev.self_of_nhds _ hDsupp]
    rw [directional_sum hs X S _ y₀ (fun p _ => orbit_smooth hs y₀ (hterm p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.val ∈ s
    · simp only [Set.indicator_of_mem hp]
      rw [directional_theta hs θ X (x⁻¹ * p.val) y₀ hcen.1]
      exact hcen.2 X' _
    · simp only [Set.indicator_of_notMem hp]
      unfold adelicDirectionalValue
      simp only [mvfderiv_const, zero_apply]

end Sum

/-- Iterated right derivatives keep smooth slices, the right level and a closed support
bound. -/
theorem iterated_slices {L : Subgroup Gf} {C : Set A} (hCc : IsClosed C) {h : A → ℂ} :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => h (pair F G y b))) →
    (∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) →
    Function.support h ⊆ C → ∀ v : List (smoothModel F d),
      (∀ b : Gf, ContMDiff I∞ IC ∞
          (fun y : G∞ => adelicIteratedDirectionalValue hs v h (pair F G y b))) ∧
        (∀ l ∈ L, ∀ x, adelicIteratedDirectionalValue hs v h (x * ofFinite F G l) =
          adelicIteratedDirectionalValue hs v h x) ∧
        Function.support (adelicIteratedDirectionalValue hs v h) ⊆ C := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro hS hR hsupp v
  induction v with
  | nil => exact ⟨hS, hR, hsupp⟩
  | cons X v ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨h1', h2'⟩ := directional_slices hs X h1 h2
    refine ⟨h1', h2', ?_⟩
    exact (support_directional_subset hs X _).trans (closure_minimal h3 hCc)

section Main

variable [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (θ : G ≅ G)

local notation "θ∞" => G.affinePointsTarget θ.hom (CommAlgCat.of F (InfiniteAdeleRing F))
local notation "θf" => G.affinePointsTarget θ.hom (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))

/-- The twisted sum is the restricted rational sum of the central average with trivial
character and trivial shift. -/
theorem twistedSum_eq (h : A → ℂ) (s : Set A) (x y : A) :
    twistedSum hG θ h s x y = rationalSum (rationalSubgroup F G)
      (adelicPointsIso F θ).toMulEquiv 1 (average hG h) s x y 1 := by
  simp only [twistedSum, rationalSum, average, one_mul, MonoidHom.one_apply, Circle.coe_one]
  rfl

/-- Iterated right derivatives of the twisted sum: the derivative along the word `w` is the
twisted sum of the derivative of the test along the word transported by `dθ`. -/
theorem iterated_twistedSum {L : Subgroup Gf} (hL : IsOpen (L : Set Gf)) {C : Set A}
    (hC : IsCompact C) {h : A → ℂ} (s : Set A) (x : A) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    (∀ b : Gf, ContMDiff I∞ IC ∞ (fun y : G∞ => h (pair F G y b))) →
    (∀ l ∈ L, ∀ x, h (x * ofFinite F G l) = h x) →
    Function.support h ⊆ C → ∀ w : List (smoothModel F d),
      adelicIteratedDirectionalValue hs w (twistedSum hG θ h s x) =
        twistedSum hG θ (adelicIteratedDirectionalValue hs
          (w.map fun X : smoothModel F d => (mfderiv I∞ I∞ θ∞ 1 X : smoothModel F d)) h) s x := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro hS hR hsupp w
  induction w with
  | nil => rfl
  | cons X w ih =>
    obtain ⟨h1, h2, h3⟩ := iterated_slices hs hC.isClosed hS hR hsupp
      (w.map fun X : smoothModel F d => (mfderiv I∞ I∞ θ∞ 1 X : smoothModel F d))
    rw [List.map_cons, adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_cons,
      ih]
    funext y
    exact (twistedSum_slices hs hG θ hL hC s x h1 h2 h3).2.2 X y

end Main

end Langlands.TraceFormula.GeometricKernel.Adelic.KernelGrowthProof

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints InfiniteAdelicGroupPoints Geometry.Manifold
  IsDedekindDomain KernelGrowthProof

/-- For a test function `f`, the restricted twisted rational sums of its central average have
a common open right level, are continuous with smooth infinite slices, and every iterated right
derivative grows at most like a fixed power of the adelic height of the first variable,
uniformly in the restriction and the second variable. -/
theorem kernelGrowthStatement : KernelGrowthStatement := by
  intro F _ _ G _ _ _ hG d hs N ρ hN hρ θ f hf
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro A Φ
  obtain ⟨L, hLo, hLR⟩ := hf.1.2.2
  have hS : ∀ b : FiniteAdelicGroupPoints F G,
      ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞
        (fun y : InfiniteAdelicGroupPoints F G => f (pair F G y b)) :=
    fun b => (isPlotSmooth_iff_contMDiff F G hs _).mp (hf.1.2.1 b)
  have hC : IsCompact (tsupport f) := hf.2.1
  have hsupp : Function.support f ⊆ tsupport f := subset_tsupport f
  have hΦ : ∀ s x, Φ s x = twistedSum hG θ f s x := fun s x =>
    funext fun y => (twistedSum_eq hG θ f s x y).symm
  have hL' : IsOpen ((L.comap (G.affinePointsTarget θ.hom
      (CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F))) :
        Subgroup (FiniteAdelicGroupPoints F G)) : Set (FiniteAdelicGroupPoints F G)) :=
    hLo.preimage (continuous_thetaFinite θ)
  obtain ⟨e, he⟩ := rationalSum_average_bound hG ρ hN hρ
  obtain ⟨M, hM, hMb⟩ := he (tsupport f) hC
  refine ⟨_, e, hL', fun s x => ?_, fun w => ?_⟩
  · obtain ⟨h1, h2, -⟩ := twistedSum_slices hs hG θ hLo hC s x hS hLR hsupp
    rw [hΦ]
    exact ⟨continuous_of_slices hL' (fun b => (h1 b).continuous) h2, h1, h2⟩
  · obtain ⟨h1, h2, h3⟩ := iterated_slices hs (isClosed_tsupport f) hS hLR hsupp
      (w.map fun X : smoothModel F d =>
        (mfderiv 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, smoothModel F d)
          (G.affinePointsTarget θ.hom (CommAlgCat.of F (InfiniteAdeleRing F))) 1 X :
            smoothModel F d))
    have hcont := continuous_of_slices hLo (fun b => (h1 b).continuous) h2
    obtain ⟨c, hc⟩ := hcont.bounded_above_of_compact_support
      (HasCompactSupport.intro hC fun g hg => Function.notMem_support.mp fun hn => hg (h3 hn))
    refine ⟨M * max c 0, mul_nonneg hM (le_max_right _ _), fun s x y => ?_⟩
    rw [hΦ, iterated_twistedSum hs hG θ hLo hC s x hS hLR hsupp w, twistedSum_eq]
    exact hMb _ _ _ h3 (fun g => (hc g).trans (le_max_left _ _)) s x y

end Langlands.TraceFormula.GeometricKernel.Adelic
