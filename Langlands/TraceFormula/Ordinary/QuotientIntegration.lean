import Langlands.TraceFormula.Ordinary.Products
import Langlands.Analysis.Local.QuotientMeasure

/-! # Quotient integration for central-character test functions

Integration over `Z\G` (the cosets `Z g`, `LeftQuotient Z`) for a closed subgroup `Z` and
`ζ⁻¹`-equivariant test functions.

* Descent: a `Z`-invariant function descends to `Z\G`; it is continuous if the function is, and
  has compact support if the function vanishes off `Z C` with `C` compact (`continuous_descend`,
  `hasCompactSupport_descend`).
* The pairing `⟨f₁, f₂⟩ = ∫_{Z\G} f₁ conj(f₂) dν` of two continuous test functions
  (`quotientPairing`), with `conj ⟨f₁, f₂⟩ = ⟨f₂, f₁⟩` and linearity in `f₁`.
* The average `f_ζ(x) = ∫_Z ζ(z) f(z x) dz` of a compactly supported continuous function is a
  continuous test function (`centralAverage_mem_continuousTestSubmodule`), and for a compatible
  quotient measure `∫_G f conj(g) = ∫_{Z\G} f_ζ conj(g)` (`integral_mul_conj_eq`).
* For central `Z`, the convolution `(f₁ * f₂)(x) = ∫_{Z\G} f₁(y) f₂(y⁻¹ x) dν(y)` is again a
  continuous test function (`quotientConvolution_mem_continuousTestSubmodule`).
-/

noncomputable section

open MeasureTheory Topology Filter Function Langlands.QuotientIntegration
open scoped Pointwise ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Z : Subgroup G}

section Descent

omit [IsTopologicalGroup G] in
theorem continuous_leftQuotient_mk : Continuous (Quotient.mk (QuotientGroup.rightRel Z)) :=
  continuous_quot_mk

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A descended function vanishes off the image of `C` if the function vanishes off `Z C`. -/
theorem descend_eq_zero_of_notMem_image {φ : G → ℂ} (hφ : ∀ z : Z, ∀ x, φ (z.val * x) = φ x)
    {C : Set G} (hC : support φ ⊆ (Z : Set G) * C) {q : LeftQuotient Z}
    (hq : q ∉ Quotient.mk (QuotientGroup.rightRel Z) '' C) : descend Z φ hφ q = 0 := by
  induction q using Quotient.inductionOn with
  | h x =>
    by_contra hx
    obtain ⟨z, hz, c, hc, rfl⟩ := Set.mem_mul.mp (hC (show φ x ≠ 0 from hx))
    exact hq ⟨c, hc, Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using hz))⟩

omit [IsTopologicalGroup G] in
theorem continuous_descend {φ : G → ℂ} (hφ : ∀ z : Z, ∀ x, φ (z.val * x) = φ x)
    (h : Continuous φ) : Continuous (descend Z φ hφ) :=
  h.quotient_lift _

/-- For closed `Z`, a `Z`-invariant function vanishing off `Z C`, `C` compact, descends to a
function with compact support on `Z\G`. -/
theorem hasCompactSupport_descend (hZ : IsClosed (Z : Set G)) {φ : G → ℂ}
    (hφ : ∀ z : Z, ∀ x, φ (z.val * x) = φ x) {C : Set G} (hCc : IsCompact C)
    (hC : support φ ⊆ (Z : Set G) * C) : HasCompactSupport (descend Z φ hφ) := by
  have := leftQuotient_t2Space Z hZ
  exact HasCompactSupport.intro (hCc.image continuous_leftQuotient_mk)
    fun q hq => descend_eq_zero_of_notMem_image hφ hC hq

end Descent

section Pairing

variable {ζ : Z →* Circle}

/-- `f₁ conj(f₂)` on `Z\G`; it is `Z`-invariant since `|ζ| = 1`. -/
def quotientMulConj (f₁ f₂ : continuousTestSubmodule Z ζ) : LeftQuotient Z → ℂ :=
  descend Z (fun x => f₁.1 x * conj (f₂.1 x))
    (IsEquivariant.one_apply (IsEquivariant.mul_conj f₁.2.2.1 f₂.2.2.1))

omit [IsTopologicalGroup G] in
@[simp] theorem quotientMulConj_mk (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) :
    quotientMulConj f₁ f₂ (Quotient.mk _ x) = f₁.1 x * conj (f₂.1 x) :=
  rfl

omit [IsTopologicalGroup G] in
theorem continuous_quotientMulConj (f₁ f₂ : continuousTestSubmodule Z ζ) :
    Continuous (quotientMulConj f₁ f₂) :=
  continuous_descend _ (f₁.2.1.mul (Complex.continuous_conj.comp f₂.2.1))

theorem hasCompactSupport_quotientMulConj (hZ : IsClosed (Z : Set G))
    (f₁ f₂ : continuousTestSubmodule Z ζ) : HasCompactSupport (quotientMulConj f₁ f₂) := by
  obtain ⟨C, hC, hfC⟩ := f₁.2.2.2
  refine hasCompactSupport_descend hZ _ hC ?_
  intro x hx
  exact hfC (subset_tsupport f₁.1 (left_ne_zero_of_mul hx))

variable [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]

/-- The pairing `⟨f₁, f₂⟩ = ∫_{Z\G} f₁ conj(f₂) dν`. -/
def quotientPairing (ν : Measure (LeftQuotient Z)) (f₁ f₂ : continuousTestSubmodule Z ζ) : ℂ :=
  ∫ q, quotientMulConj f₁ f₂ q ∂ν

theorem integrable_quotientMulConj (hZ : IsClosed (Z : Set G)) (ν : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts ν] (f₁ f₂ : continuousTestSubmodule Z ζ) :
    Integrable (quotientMulConj f₁ f₂) ν :=
  (continuous_quotientMulConj f₁ f₂).integrable_of_hasCompactSupport
    (hasCompactSupport_quotientMulConj hZ f₁ f₂)

omit [IsTopologicalGroup G] [BorelSpace (LeftQuotient Z)] in
theorem conj_quotientPairing (ν : Measure (LeftQuotient Z))
    (f₁ f₂ : continuousTestSubmodule Z ζ) :
    conj (quotientPairing ν f₁ f₂) = quotientPairing ν f₂ f₁ := by
  unfold quotientPairing
  rw [← integral_conj]
  congr 1
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [quotientMulConj_mk, quotientMulConj_mk, map_mul, Complex.conj_conj, mul_comm]

theorem quotientPairing_add_left (hZ : IsClosed (Z : Set G)) (ν : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts ν] (f₁ f₁' f₂ : continuousTestSubmodule Z ζ) :
    quotientPairing ν (f₁ + f₁') f₂ = quotientPairing ν f₁ f₂ + quotientPairing ν f₁' f₂ := by
  unfold quotientPairing
  rw [← integral_add (integrable_quotientMulConj hZ ν f₁ f₂)
    (integrable_quotientMulConj hZ ν f₁' f₂)]
  congr 1
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (f₁.1 x + f₁'.1 x) * conj (f₂.1 x) =
      f₁.1 x * conj (f₂.1 x) + f₁'.1 x * conj (f₂.1 x)
    ring

omit [IsTopologicalGroup G] [BorelSpace (LeftQuotient Z)] in
theorem quotientPairing_smul_left (ν : Measure (LeftQuotient Z)) (c : ℂ)
    (f₁ f₂ : continuousTestSubmodule Z ζ) :
    quotientPairing ν (c • f₁) f₂ = c * quotientPairing ν f₁ f₂ := by
  unfold quotientPairing
  rw [← integral_const_mul]
  congr 1
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    change (c * f₁.1 x) * conj (f₂.1 x) = c * (f₁.1 x * conj (f₂.1 x))
    ring

end Pairing

section Parametric

/-- Continuity of a parametric integral whose integrands, for parameters in a compact set,
vanish off a common compact set. -/
private theorem continuous_integral_of_support_subset {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsLocallyFiniteMeasure μ] {F : X → Y → ℂ}
    (hF : Continuous F.uncurry)
    (hs : ∀ N : Set X, IsCompact N → ∃ s : Set Y, IsCompact s ∧ ∀ x ∈ N, ∀ y ∉ s, F x y = 0) :
    Continuous fun x => ∫ y, F x y ∂μ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds x₀
  obtain ⟨s, hsc, hs0⟩ := hs N hNc
  have h1 : Continuous fun x => ∫ y in s, F x y ∂μ :=
    continuous_parametric_integral_of_continuous hF hsc
  refine h1.continuousAt.congr (eventually_of_mem hN fun x hx => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hs0 x hx y hy

end Parametric

section CentralAverage

variable [MeasurableSpace ↥Z] [BorelSpace ↥Z] (μZ : Measure ↥Z) (ζ : Z →* Circle)

/-- The average `f_ζ(x) = ∫_Z ζ(z) f(z x) dz` over the central subgroup. -/
def centralAverage (f : G → ℂ) (x : G) : ℂ :=
  ∫ z : Z, (ζ z : ℂ) * f (z.val * x) ∂μZ

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace ↥Z] in
theorem centralAverage_mul [MeasurableMul ↥Z] [μZ.IsMulRightInvariant] (f : G → ℂ) (z : Z)
    (x : G) : centralAverage μZ ζ f (z.val * x) = (ζ z : ℂ)⁻¹ * centralAverage μZ ζ f x := by
  unfold centralAverage
  calc (∫ w : Z, (ζ w : ℂ) * f (w.val * (z.val * x)) ∂μZ)
      = ∫ w : Z, (ζ z : ℂ)⁻¹ * ((ζ (w * z) : ℂ) * f ((w * z).val * x)) ∂μZ := by
        congr 1
        ext w
        rw [Subgroup.coe_mul, mul_assoc w.val z.val x, map_mul, Circle.coe_mul,
          mul_comm (ζ w : ℂ) (ζ z : ℂ), mul_assoc (ζ z : ℂ),
          inv_mul_cancel_left₀ (Circle.coe_ne_zero (ζ z))]
    _ = (ζ z : ℂ)⁻¹ * ∫ w : Z, (ζ w : ℂ) * f (w.val * x) ∂μZ := by
        rw [integral_const_mul]
        exact congrArg ((ζ z : ℂ)⁻¹ * ·)
          (integral_mul_right_eq_self (μ := μZ) (fun w : Z => (ζ w : ℂ) * f (w.val * x)) z)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace ↥Z] in
/-- `f_ζ` is `ζ⁻¹`-equivariant, for a right-invariant measure on `Z`. -/
theorem isEquivariant_centralAverage [MeasurableMul ↥Z] [μZ.IsMulRightInvariant] (f : G → ℂ) :
    IsEquivariant Z ζ (centralAverage μZ ζ f) :=
  centralAverage_mul μZ ζ f

omit [BorelSpace ↥Z] in
/-- For closed `Z`, `f_ζ` vanishes off `Z · tsupport f`. -/
theorem hasCompactSupportModulo_centralAverage (hZ : IsClosed (Z : Set G)) {f : G → ℂ}
    (hf : HasCompactSupport f) : HasCompactSupportModulo Z (centralAverage μZ ζ f) := by
  refine ⟨tsupport f, hf, closure_minimal ?_ (hZ.mul_right_of_isCompact hf)⟩
  intro x hx
  by_contra hmem
  apply hx
  have h0 : ∀ z : Z, (ζ z : ℂ) * f (z.val * x) = 0 := by
    intro z
    have hz : f (z.val * x) = 0 := by
      by_contra hne
      apply hmem
      refine Set.mem_mul.mpr ⟨(z⁻¹ : Z).val, (z⁻¹).2, z.val * x, subset_tsupport f hne, ?_⟩
      simp
    rw [hz, mul_zero]
  simp only [centralAverage, h0, integral_zero]

/-- For closed `Z` and a continuous character `ζ`, `f_ζ` is continuous. -/
theorem continuous_centralAverage [FirstCountableTopology G] [LocallyCompactSpace G]
    [IsLocallyFiniteMeasure μZ] (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Continuous (centralAverage μZ ζ f) := by
  show Continuous fun x => ∫ z : Z, (ζ z : ℂ) * f (z.val * x) ∂μZ
  refine continuous_integral_of_support_subset ?_ ?_
  · exact ((continuous_subtype_val.comp hζ).comp continuous_snd).mul
      (hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
  · intro N hN
    refine ⟨Subtype.val ⁻¹' (tsupport f * N⁻¹),
      hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (hfc.mul hN.inv), ?_⟩
    intro x hx z hz
    have hzx : f (z.val * x) = 0 := by
      by_contra hne
      apply hz
      show z.val ∈ tsupport f * N⁻¹
      exact Set.mem_mul.mpr ⟨z.val * x, subset_tsupport f hne, x⁻¹, Set.inv_mem_inv.mpr hx,
        by simp⟩
    rw [hzx, mul_zero]

/-- The average `f ↦ f_ζ` maps a compactly supported continuous function to a continuous
test function. -/
theorem centralAverage_mem_continuousTestSubmodule [FirstCountableTopology G]
    [LocallyCompactSpace G] [MeasurableMul ↥Z] [μZ.IsMulRightInvariant]
    [IsLocallyFiniteMeasure μZ] (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    centralAverage μZ ζ f ∈ continuousTestSubmodule Z ζ :=
  ⟨continuous_centralAverage μZ ζ hZ hζ hf hfc, isEquivariant_centralAverage μZ ζ f,
    hasCompactSupportModulo_centralAverage μZ ζ hZ hfc⟩

end CentralAverage

section Unfolding

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace ↥Z] [BorelSpace ↥Z] [MeasurableMul ↥Z]
  [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)]
  (μG : Measure G) (μZ : Measure ↥Z) [μZ.IsMulRightInvariant] {ζ : Z →* Circle}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [BorelSpace ↥Z] [MeasurableMul ↥Z] [MeasurableSpace (LeftQuotient Z)]
  [BorelSpace (LeftQuotient Z)] [μZ.IsMulRightInvariant] in
/-- The orbit integral of `f conj(g)` for an equivariant `g` is `f_ζ(x) conj(g(x))`. -/
theorem orbitAverage_mul_conj {g : G → ℂ} (hg : IsEquivariant Z ζ g) (f : G → ℂ) (x : G) :
    orbitAverage Z μZ (fun y => f y * conj (g y)) x = centralAverage μZ ζ f x * conj (g x) := by
  unfold orbitAverage centralAverage
  rw [← integral_mul_const]
  congr 1
  ext z
  have h := hg.conj z x
  simp only at h
  show f (z.val * x) * conj (g (z.val * x)) = (ζ z : ℂ) * f (z.val * x) * conj (g x)
  rw [h, MonoidHom.inv_apply, Circle.coe_inv, inv_inv]
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [BorelSpace ↥Z] [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)] in
/-- The quotient average of `f conj(g)` is the descent of `f_ζ conj(g)`. -/
theorem quotientAverage_mul_conj {g : G → ℂ} (hg : IsEquivariant Z ζ g) (f : G → ℂ) :
    quotientAverage Z μZ (fun y => f y * conj (g y)) =
      descend Z (fun x => centralAverage μZ ζ f x * conj (g x))
        (IsEquivariant.one_apply ((isEquivariant_centralAverage μZ ζ f).mul_conj hg)) := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => exact orbitAverage_mul_conj μZ hg f x

omit [BorelSpace G] [BorelSpace ↥Z] [BorelSpace (LeftQuotient Z)] in
/-- Unfolding: for a compatible quotient measure `ν`, a compactly supported continuous `f` and a
continuous test function `g`, `∫_G f conj(g) dμ_G = ∫_{Z\G} f_ζ conj(g) dν`. -/
theorem integral_mul_conj_eq {ν : Measure (LeftQuotient Z)} (hν : IsCompatible Z μG μZ ν)
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (g : continuousTestSubmodule Z ζ) :
    ∫ x, f x * conj (g.1 x) ∂μG =
      ∫ q, descend Z (fun x => centralAverage μZ ζ f x * conj (g.1 x))
        (IsEquivariant.one_apply ((isEquivariant_centralAverage μZ ζ f).mul_conj g.2.2.1)) q ∂ν := by
  rw [← quotientAverage_mul_conj μZ g.2.2.1 f]
  exact (hν.integral_formula _ (hf.mul (Complex.continuous_conj.comp g.2.1))
    (HasCompactSupport.mul_right (f' := fun x => conj (g.1 x)) hfc)).symm

end Unfolding

section Convolution

variable {ζ : Z →* Circle} (hZ : Z ≤ Subgroup.center G)

/-- The convolution integrand `y ↦ f₁(y) f₂(y⁻¹ x)` on `Z\G`, for central `Z`. -/
def convolutionIntegrand (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) :
    LeftQuotient Z → ℂ :=
  descend Z (fun y => f₁.1 y * f₂.1 (y⁻¹ * x))
    (IsEquivariant.one_apply (IsEquivariant.convolution_integrand hZ f₁.2.2.1 f₂.2.2.1 x))

omit [IsTopologicalGroup G] in
@[simp] theorem convolutionIntegrand_mk (f₁ f₂ : continuousTestSubmodule Z ζ) (x y : G) :
    convolutionIntegrand hZ f₁ f₂ x (Quotient.mk _ y) = f₁.1 y * f₂.1 (y⁻¹ * x) :=
  rfl

omit [IsTopologicalGroup G] in
theorem convolutionIntegrand_mul (f₁ f₂ : continuousTestSubmodule Z ζ) (z : Z) (x : G)
    (q : LeftQuotient Z) :
    convolutionIntegrand hZ f₁ f₂ (z.val * x) q =
      (ζ z : ℂ)⁻¹ * convolutionIntegrand hZ f₁ f₂ x q := by
  induction q using Quotient.inductionOn with
  | h y => exact IsEquivariant.convolution_integrand_mul hZ f₂.2.2.1 f₁.1 z x y

theorem continuous_convolutionIntegrand (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) :
    Continuous (convolutionIntegrand hZ f₁ f₂ x) :=
  continuous_descend _ (f₁.2.1.mul (f₂.2.1.comp (continuous_inv.mul continuous_const)))

theorem hasCompactSupport_convolutionIntegrand (hZc : IsClosed (Z : Set G))
    (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) :
    HasCompactSupport (convolutionIntegrand hZ f₁ f₂ x) := by
  obtain ⟨C, hC, hfC⟩ := f₁.2.2.2
  refine hasCompactSupport_descend hZc _ hC ?_
  intro y hy
  exact hfC (subset_tsupport f₁.1 (left_ne_zero_of_mul hy))

variable [MeasurableSpace (LeftQuotient Z)] [BorelSpace (LeftQuotient Z)] (ν : Measure (LeftQuotient Z))

/-- The convolution `(f₁ * f₂)(x) = ∫_{Z\G} f₁(y) f₂(y⁻¹ x) dν(y)`. -/
def quotientConvolution (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) : ℂ :=
  ∫ q, convolutionIntegrand hZ f₁ f₂ x q ∂ν

omit [IsTopologicalGroup G] [BorelSpace (LeftQuotient Z)] in
theorem isEquivariant_quotientConvolution (f₁ f₂ : continuousTestSubmodule Z ζ) :
    IsEquivariant Z ζ (quotientConvolution hZ ν f₁ f₂) := by
  intro z x
  show ∫ q, convolutionIntegrand hZ f₁ f₂ (z.val * x) q ∂ν =
    (ζ z : ℂ)⁻¹ * ∫ q, convolutionIntegrand hZ f₁ f₂ x q ∂ν
  simp_rw [convolutionIntegrand_mul]
  exact integral_const_mul _ _

theorem integrable_convolutionIntegrand (hZc : IsClosed (Z : Set G))
    [IsFiniteMeasureOnCompacts ν] (f₁ f₂ : continuousTestSubmodule Z ζ) (x : G) :
    Integrable (convolutionIntegrand hZ f₁ f₂ x) ν :=
  (continuous_convolutionIntegrand hZ f₁ f₂ x).integrable_of_hasCompactSupport
    (hasCompactSupport_convolutionIntegrand hZ hZc f₁ f₂ x)

theorem continuous_quotientConvolution [FirstCountableTopology G] [LocallyCompactSpace G]
    [IsLocallyFiniteMeasure ν] (f₁ f₂ : continuousTestSubmodule Z ζ) :
    Continuous (quotientConvolution hZ ν f₁ f₂) := by
  obtain ⟨C, hC, hfC⟩ := f₁.2.2.2
  show Continuous fun x => ∫ q, convolutionIntegrand hZ f₁ f₂ x q ∂ν
  refine continuous_integral_of_support_subset ?_ ?_
  · have hq : IsQuotientMap (Prod.map (id : G → G) (leftQuotientMap Z)) :=
      (IsOpenQuotientMap.id.prodMap (leftQuotient_isOpenQuotientMap Z)).isQuotientMap
    rw [hq.continuous_iff]
    exact (f₁.2.1.comp continuous_snd).mul
      (f₂.2.1.comp ((continuous_snd.inv).mul continuous_fst))
  · intro N _
    refine ⟨_, hC.image continuous_leftQuotient_mk, fun x _ q hq => ?_⟩
    refine descend_eq_zero_of_notMem_image _ ?_ hq
    intro y hy
    exact hfC (subset_tsupport f₁.1 (left_ne_zero_of_mul hy))

omit [BorelSpace (LeftQuotient Z)] in
theorem hasCompactSupportModulo_quotientConvolution (hZc : IsClosed (Z : Set G))
    (f₁ f₂ : continuousTestSubmodule Z ζ) :
    HasCompactSupportModulo Z (quotientConvolution hZ ν f₁ f₂) := by
  obtain ⟨C₁, hC₁, hf₁⟩ := f₁.2.2.2
  obtain ⟨C₂, hC₂, hf₂⟩ := f₂.2.2.2
  refine ⟨C₁ * C₂, hC₁.mul hC₂, closure_minimal ?_ (hZc.mul_right_of_isCompact (hC₁.mul hC₂))⟩
  intro x hx
  by_contra hmem
  apply hx
  have h0 : ∀ q, convolutionIntegrand hZ f₁ f₂ x q = 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h y =>
      show f₁.1 y * f₂.1 (y⁻¹ * x) = 0
      by_contra hne
      apply hmem
      obtain ⟨z₁, hz₁, c₁, hc₁, hy⟩ :=
        Set.mem_mul.mp (hf₁ (subset_tsupport f₁.1 (left_ne_zero_of_mul hne)))
      obtain ⟨z₂, hz₂, c₂, hc₂, hy'⟩ :=
        Set.mem_mul.mp (hf₂ (subset_tsupport f₂.1 (right_ne_zero_of_mul hne)))
      refine Set.mem_mul.mpr ⟨z₁ * z₂, Z.mul_mem hz₁ hz₂, c₁ * c₂, Set.mul_mem_mul hc₁ hc₂, ?_⟩
      have hcomm : c₁ * z₂ = z₂ * c₁ := Subgroup.mem_center_iff.mp (hZ hz₂) c₁
      calc z₁ * z₂ * (c₁ * c₂) = z₁ * (z₂ * c₁) * c₂ := by simp only [mul_assoc]
        _ = z₁ * (c₁ * z₂) * c₂ := by rw [hcomm]
        _ = (z₁ * c₁) * (z₂ * c₂) := by simp only [mul_assoc]
        _ = y * (y⁻¹ * x) := by rw [hy, hy']
        _ = x := mul_inv_cancel_left y x
  simp only [quotientConvolution, h0, integral_zero]

/-- For closed central `Z`, the convolution over `Z\G` of two continuous test functions is a
continuous test function. -/
theorem quotientConvolution_mem_continuousTestSubmodule [FirstCountableTopology G]
    [LocallyCompactSpace G] [IsLocallyFiniteMeasure ν] (hZc : IsClosed (Z : Set G))
    (f₁ f₂ : continuousTestSubmodule Z ζ) :
    quotientConvolution hZ ν f₁ f₂ ∈ continuousTestSubmodule Z ζ :=
  ⟨continuous_quotientConvolution hZ ν f₁ f₂, isEquivariant_quotientConvolution hZ ν f₁ f₂,
    hasCompactSupportModulo_quotientConvolution hZ ν hZc f₁ f₂⟩

end Convolution

end Langlands.TraceFormula.Ordinary
