import Langlands.TraceFormula.TwistedDiscrete.AdelicTraceCount
import Langlands.TraceFormula.TwistedDiscrete.NormOneSpectrum
import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction
import Langlands.Global.AdelicDixmierMalliavin
import Langlands.Representation.Unitary.IntegratedConvolutionProof

/-! # Polynomial spectral counting from Hilbert–Schmidt convolutions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicGardingApproximation
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure H)
local notation "dm" => (Measure.haar : Measure M)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- Every smooth compactly supported adelic test gives a Hilbert–Schmidt operator
on the given representation space by vectorwise integration. -/
def HasHilbertSchmidtTests (ρ : Representation ℂ H E) : Prop :=
  ∀ f : CompactTest F G, ∃ T : E →L[ℂ] E, IsHilbertSchmidt T ∧
    ∀ y, T y = ∫ g, f.val g • ρ g y ∂dg

variable {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hG : IsConnectedReductive G)
  (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => ρ g x)
  (hz : ∀ g ∈ canonicalSubgroup F G, ∀ x, ρ g x = x)
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

include hG hρ hc in
/-- Apply adelic Dixmier–Malliavin and the Hilbert–Schmidt product theorem. -/
theorem HasHilbertSchmidtTests.traceClass (h : HasHilbertSchmidtTests ρ) (f : CompactTest F G) :
    ∃ T : E →L[ℂ] E, IsTraceClass T ∧ ∀ y, T y = ∫ g, f.val g • ρ g y ∂dg := by
  let π := boundedAction ρ hρ
  have hn := norm_boundedAction hρ
  have hm := aestronglyMeasurable_boundedAction dg hρ (fun x => (hc x).aestronglyMeasurable)
  have hHS (a : CompactTest F G) : IsHilbertSchmidt
      (integratedIsometricAction dg π hn hm a.val a.integrable) := by
    obtain ⟨T, hT, he⟩ := h a
    have heq : T = integratedIsometricAction dg π hn hm a.val a.integrable := by
      ext x
      exact he x
    exact heq ▸ hT
  obtain ⟨m, φ, ψ, hφψ, hsum⟩ := f.property.exists_eq_sum_convolution hG
  let w (j : Fin m) := fun g => ∫ a, φ j a * ψ j (a⁻¹ * g) ∂dg
  have hpiece (j : Fin m) (_ : j ∈ Finset.univ) : ∃ hi : Integrable (w j) dg,
      IsTraceClass (integratedIsometricAction dg π hn hm (w j) hi) := by
    let a : CompactTest F G := ⟨φ j, (hφψ j).1⟩
    let b : CompactTest F G := ⟨ψ j, (hφψ j).2⟩
    obtain ⟨hi, he⟩ := integratedActionConvolution H E dg π hn hm a.val b.val a.integrable b.integrable
    refine ⟨hi, ?_⟩
    unfold w
    rw [he]
    exact hilbertSchmidtProductTraceClass _ _ _ _ (hHS b) (hHS a)
  obtain ⟨hi, ht⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum dg π hn hm
    Finset.univ w hpiece
  have hf : f.val = ∑ j, w j := by funext g; simpa only [Finset.sum_apply] using hsum g
  refine ⟨_, ht, fun y => ?_⟩
  rw [hf]
  rfl

include hG hρ hz in
omit [CompleteSpace E] in
private theorem frameBall_displacement {y : E} (hy : ‖y‖ = 1) {R : ℝ} {s : ℂ} (hsR : ‖s‖ ≤ R)
    (h : y ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s)
    {δ : ℝ} {g : H} (hg : g ∈ frameBall hs X U δ) : ‖ρ g y - y‖ ≤ Real.sqrt R * δ := by
  obtain ⟨c, hc, l, hl, k, hk, rfl⟩ := hg
  have he : SmoothEigenrow hs (normOneTangent hs hG ∘ X) ρ y s := h.2
  have hp (a : M) : ρ (ofInfinite F G (normOneInf hG a)) y = ρ (ofInfinite F G a) y := by
    obtain ⟨z, hza⟩ := exists_canonicalSubgroup_mul_projection hG (ofInfinite F G a)
    change ofInfinite F G a = z.val * normOneEnd hG ((ofInfinite F G).toMonoidHom a) at hza
    rw [(normOneInf_smooth hs hG).2 a] at hza
    conv_rhs => rw [hza, map_mul, Module.End.mul_apply, hz _ z.property]
    rfl
  have hb (p : Fin n × ℝ) : ‖ρ (ofInfinite F G (c p.1 p.2)) y - y‖ ≤ Real.sqrt R * |p.2| := by
    rw [← hp]
    exact he.displacement hρ hy hsR (i := p.1) ((hc p.1).project hG) p.2
  rw [map_mul, Module.End.mul_apply, h.1.2 k hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg R))
  clear hl
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, Module.End.one_apply,
      sub_self, norm_zero, mul_zero, le_refl]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons, mul_add]
    exact (norm_move_mul_le hρ y _ _).trans (add_le_add (hb p) ih)

include hρ hc hz in
/-- For actions trivial on the split centre, Hilbert–Schmidt smoothing supplies
polynomial counting in any spanning frame projected to norm-one directions. -/
theorem HasHilbertSchmidtTests.eigenrowBound (h : HasHilbertSchmidtTests ρ)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ EigenrowBound hs (normOneTangent hs hG ∘ X) ρ U C b := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  choose c hflow using fun i => exists_directionalFlow hs (X i)
  have hsc : ∀ i, ContMDiff 𝓘(ℝ) I∞ ∞ (c i) := fun i => (hflow i).1
  obtain ⟨ε, hε, hεn, hb⟩ := exists_smoothFrameTests dm hsc (fun i => (hflow i).2.1) X
    (fun i => (hflow i).2.2.2) hX (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
  let P (y : E) := ∀ k ∈ U, ρ (ofFinite F G k) y = y
  let Low (R : ℝ) (y : E) := ∃ s : ℂ, ‖s‖ ≤ R ∧
    y ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s
  let D (y : E) (a : M) := ⟪y, ρ (ofInfinite F G a) y⟫_ℂ
  have hcπ (y : E) := (hc y).comp (ofInfinite F G).continuous
  have hD (y : E) : Continuous (D y) := continuous_const.inner (hcπ y)
  have htr (f : ManifoldTestFunction I∞ M) : ∃ T : E →L[ℂ] E, IsTraceClass T ∧
      ∀ y, P y → ⟪y, T y⟫_ℂ = ∫ a, (f : M → ℂ) a * D y a ∂dm := by
    have hf := liftArchimedeanKernel_isTestFunction hs U.toSubgroup U.isOpen hU
      (f : M → ℂ) f.hasCompactSupport f.contMDiff
    obtain ⟨T, hT, he⟩ := h.traceClass hG hρ hc ⟨_, hf⟩
    refine ⟨T, hT, fun y hy => ?_⟩
    have hl := integral_liftArchimedeanKernel (boundedAction ρ hρ) U.toSubgroup U.isOpen hU
      (f : M → ℂ) f.contMDiff.continuous f.hasCompactSupport y (hc y) hy
    have hi : Integrable (fun a => (f : M → ℂ) a • ρ (ofInfinite F G a) y) dm :=
      (f.contMDiff.continuous.smul (hcπ y)).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    rw [(he y).trans hl]
    refine (integral_inner (𝕜 := ℂ) hi y).symm.trans (integral_congr_ae ?_)
    exact Filter.Eventually.of_forall fun a => inner_smul_right _ _ _
  have hpos (R : ℝ) (hR : 1 ≤ R) (y : E) (_ : P y) (hl : Low R y) (hy : ‖y‖ = 1)
      (a : M) (ha : a ∈ frameBox c (ε * R⁻¹)) : 1 / 2 ≤ (D y a).re := by
    obtain ⟨s, hsR, hy'⟩ := hl
    have hm : ofInfinite F G a ∈ levelBox U (frameBox c (ε * R⁻¹)) := by
      change infinite F G (ofInfinite F G a) ∈ _ ∧ finite F G (ofInfinite F G a) ∈ U
      rw [infinite_ofInfinite, finite_ofInfinite]
      exact ⟨ha, U.one_mem⟩
    have hp := zero_lt_one.trans_le hR
    let z := ρ (ofInfinite F G a) y
    have hd : ‖z - y‖ ≤ 1 / 2 := by
      refine (frameBall_displacement hG hρ hz hy hsR hy' (levelBox_frameBox_subset hflow U _ hm)).trans ?_
      calc
        _ ≤ R * (n * (ε * R⁻¹)) := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_self_iff.mpr (Or.inr hR)) (by positivity)
        _ = n * ε := by field_simp
        _ ≤ 1 / 2 := by
          have h := (le_div_iff₀ (by positivity)).mp hεn
          linarith
    have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm y (y - z))
    rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hy,
      RCLike.ofReal_one, one_pow, Complex.one_re, one_mul, norm_sub_rev] at hb
    change 1 / 2 ≤ (⟪y,z⟫_ℂ).re
    linarith
  obtain ⟨C, b, hC, hc'⟩ := hb.polynomialBound P Low D hD htr hpos
  refine ⟨C, b, hC, fun R hR I _ e he hel => hc' R hR I e he (fun i k hk => ?_) hel⟩
  obtain ⟨s, -, hi⟩ := hel i
  exact hi.1.2 _ (show ofFinite F G k ∈ finiteLevel U from ⟨k, hk, rfl⟩)

/-- Build the counted spectrum of a unitary action trivial on the split centre. -/
def HasHilbertSchmidtTests.countedSpectrum (h : HasHilbertSchmidtTests ρ)
    {K : Subgroup M} {J : Finset (Fin n)} (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M)) :
    CountedDiscreteSpectrum hs ρ := by
  classical
  have hb (U : OpenSubgroup Hf) : ∃ (C : ℝ) (b : ℕ), IsCompact (U : Set Hf) →
      EigenrowBound hs (normOneTangent hs hG ∘ X) ρ U C b := by
    by_cases hu : IsCompact (U : Set Hf)
    · obtain ⟨C, b, -, hb⟩ := h.eigenrowBound hG hρ hc hz hu hs hX.1
      exact ⟨C, b, fun _ => hb⟩
    · exact ⟨0, 0, fun h0 => (hu h0).elim⟩
  choose C b hcount using hb
  exact hX.countedSpectrum hG hK hρ (fun y => (hc y).comp (ofInfinite F G).continuous) C b hcount

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
