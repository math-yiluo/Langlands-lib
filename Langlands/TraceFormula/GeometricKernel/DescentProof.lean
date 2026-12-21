import Langlands.TraceFormula.GeometricKernel.Descent
import Langlands.Endoscopy.Truncation.KernelFinitenessProof
import Langlands.Global.AdelicConstantTermAverage
import Langlands.Global.AdelicConstantTermTransitivity

/-! # Descent of the parabolic kernel to the rational radical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open Global GroupScheme Endoscopy.Truncation

namespace ParabolicDescent

section Reindex

variable {A : Type*} [Group A] {P N : Subgroup A} {Λ : Subgroup N}
  {θ : A ≃* A} {ω : A →* Circle} {f : A → ℂ} {s : Set A}

/-- Both changes of rational index use the permutation `p ↦ t⁻¹ * p * θ u`.
The identity `n * y' = u * (m * y)` specifies the remaining argument. -/
theorem rationalSum_reindex {t u : A} (ht : t ∈ P) (hu : θ u ∈ P)
    (hs : ∀ p ∈ P, t⁻¹ * p * θ u ∈ s ↔ p ∈ s)
    (x y y' n m : A) (hω : ω y' = ω y) (hn : n * y' = u * (m * y)) :
    rationalSum P θ ω f s (t * x) y' n = rationalSum P θ ω f s x y m := by
  let e : P ≃ P := (Equiv.mulLeft (⟨t, ht⟩ : P)⁻¹).trans (Equiv.mulRight ⟨θ u, hu⟩)
  unfold rationalSum
  refine Eq.trans ?_ (Equiv.tsum_eq e _)
  refine tsum_congr fun p => ?_
  have he : (e p).val = t⁻¹ * p.val * θ u := rfl
  rw [he]
  by_cases hp : p.val ∈ s
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((hs _ p.property).mpr hp),
      hω, hn, map_mul, mul_inv_rev]
    simp only [mul_assoc]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hs _ p.property).mp hp)]

/-- The chosen representative in `quotientSum` may be replaced by any representative. -/
theorem quotientSum_mk (hr : ∀ r : Λ, θ r.val.val ∈ P)
    (hs : ∀ p ∈ P, ∀ r : Λ, p * θ r.val.val ∈ s ↔ p ∈ s)
    (x y : A) (n : N) :
    quotientSum P N Λ θ ω f s x y (LeftCosetSpace.mk Λ n) =
      rationalSum P θ ω f s x y n.val := by
  let m : N := (LeftCosetSpace.mk Λ n).out
  have he : LeftCosetSpace.mk Λ n = LeftCosetSpace.mk Λ m :=
    (Quotient.out_eq (LeftCosetSpace.mk Λ n)).symm
  let r : Λ := ⟨m * n⁻¹, (LeftCosetSpace.mk_eq_mk_iff Λ n m).mp he⟩
  have hm : m.val * y = r.val.val * (n.val * y) := by
    change m.val * y = m.val * n.val⁻¹ * (n.val * y)
    simp only [mul_assoc, inv_mul_cancel_left]
  have h := rationalSum_reindex (f := f) (ω := ω) P.one_mem (hr r)
    (fun p hp => by simpa only [inv_one, one_mul] using hs p hp r) x y y m.val n.val rfl hm
  rw [one_mul] at h
  exact h

/-- Central translations commute past the group factors and disappear by the
trivial central characters of the test and of `ω`. -/
theorem rationalSum_central {Z : Subgroup A} (hZ : Z ≤ Subgroup.center A)
    (hθ : ∀ w ∈ Z, θ w ∈ Z) (hω : ∀ w ∈ Z, ω w = 1)
    (hf : ∀ z ∈ Z, ∀ g, f (z * g) = f g) (z w : Z) (x y n : A) :
    rationalSum P θ ω f s (z.val * x) (w.val * y) n = rationalSum P θ ω f s x y n := by
  have hz := Z.inv_mem z.property
  have hw := hθ w.val w.property
  have hcomm (a : A) (ha : a ∈ Z) := Subgroup.mem_center_iff.mp (hZ ha)
  unfold rationalSum
  refine tsum_congr fun p => ?_
  by_cases hp : p.val ∈ s
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, map_mul ω, hω _ w.property,
      one_mul, mul_inv_rev, hcomm _ hz x⁻¹, ← mul_assoc n, hcomm _ w.property n,
      mul_assoc w.val, map_mul θ, mul_assoc z.val⁻¹, mul_assoc z.val⁻¹,
      ← mul_assoc (x⁻¹ * p.val), hcomm _ hw, mul_assoc (θ w.val), hf _ hz, hf _ hw]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]

end Reindex

section Analysis

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A] {P Γ N : Subgroup A} {Λ : Subgroup N}
  {θ : A ≃ₜ* A} {ω : A →* Circle} {f : A → ℂ} {s : Set A}

/-- The mask is tested at the fixed rational index. Local finiteness on the
ambient rational group therefore gives continuity for an arbitrary mask. -/
theorem summable_continuous_rationalSum (hP : P ≤ Γ) (hω : Continuous ω) (hf : Continuous f)
    (hfin : ∀ C D : Set A, IsCompact C → IsCompact D →
      {δ : Γ | ∃ x ∈ C, ∃ y ∈ D, f (x⁻¹ * δ.val * θ y) ≠ 0}.Finite) :
    (∀ x y n : A, Summable (fun p : P => s.indicator
      (fun d => (ω y : ℂ) * f (x⁻¹ * d * θ (n * y))) p.val)) ∧
    Continuous (fun v : A × A × A => rationalSum P θ.toMulEquiv ω f s v.1 v.2.1 v.2.2) := by
  let b (v : A × A × A) := v.2.2 * v.2.1
  have hb : Continuous b := (continuous_snd.comp continuous_snd).mul
    (continuous_fst.comp continuous_snd)
  let term (p : P) (v : A × A × A) := s.indicator
    (fun d => (ω v.2.1 : ℂ) * f (v.1⁻¹ * d * θ (b v))) p.val
  have hc (p : P) : Continuous (term p) := by
    by_cases hp : p.val ∈ s
    · simp only [term, Set.indicator_of_mem hp]
      have hcoe : Continuous (fun y : A => (ω y : ℂ)) := continuous_subtype_val.comp hω
      exact (hcoe.comp (continuous_fst.comp continuous_snd)).mul
        (hf.comp ((continuous_fst.inv.mul continuous_const).mul (θ.continuous.comp hb)))
    · simp only [term, Set.indicator_of_notMem hp]
      exact continuous_const
  have hloc : LocallyFinite (fun p : P => Function.support (term p)) := by
    intro v
    obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds v
    refine ⟨B, hB, ?_⟩
    have h := hfin _ _ (hBc.image continuous_fst) (hBc.image hb)
    refine (h.preimage (Subgroup.inclusion_injective hP).injOn).subset ?_
    rintro p ⟨w, hw, hwB⟩
    refine ⟨w.1, ⟨w, hwB, rfl⟩, b w, ⟨w, hwB, rfl⟩, ?_⟩
    change f (w.1⁻¹ * p.val * θ (b w)) ≠ 0
    intro he
    apply hw
    by_cases hp : p.val ∈ s <;> simp [term, hp, he]
  refine ⟨fun x y n => summable_of_hasFiniteSupport (hloc.point_finite (x, y, n)), ?_⟩
  have he : (fun v : A × A × A => rationalSum P θ.toMulEquiv ω f s v.1 v.2.1 v.2.2) =
      fun v => ∑ᶠ p : P, term p v := by
    funext v
    exact tsum_eq_finsum (f := fun p => term p v) (hloc.point_finite v)
  rw [he]
  exact continuous_finsum hc hloc

omit [LocallyCompactSpace A] in
/-- Joint continuity descends through two products with the open coset projection. -/
theorem continuous_quotientSum
    (hval : ∀ x y (n : N), quotientSum P N Λ θ.toMulEquiv ω f s x y (LeftCosetSpace.mk Λ n) =
      rationalSum P θ.toMulEquiv ω f s x y n.val)
    (hc : Continuous (fun v : A × A × A => rationalSum P θ.toMulEquiv ω f s v.1 v.2.1 v.2.2)) :
    Continuous (fun v : A × A × LeftCosetSpace Λ =>
      quotientSum P N Λ θ.toMulEquiv ω f s v.1 v.2.1 v.2.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap
    (LeftCosetSpace.isOpenQuotientMap_mk Λ))).continuous_comp_iff]
  change Continuous (fun v : A × A × N =>
    quotientSum P N Λ θ.toMulEquiv ω f s v.1 v.2.1 (LeftCosetSpace.mk Λ v.2.2))
  simp_rw [hval]
  exact hc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

end Analysis

/-- Integrating the last coordinate over a compact finite-measure space. -/
theorem compact_average {X Q : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [FirstCountableTopology X] [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q] (ν : Measure Q) [IsFiniteMeasure ν]
    {S : X → X → Q → ℂ} (hc : Continuous (fun v : X × X × Q => S v.1 v.2.1 v.2.2)) :
    (∀ x y, Integrable (S x y) ν) ∧ Continuous (fun v : X × X => ∫ q, S v.1 v.2 q ∂ν) := by
  have h : Continuous (Function.uncurry (fun v : X × X => S v.1 v.2)) :=
    hc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  refine ⟨fun x y => (h.uncurry_left (x, y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous («μ» := ν) h isCompact_univ

end ParabolicDescent

open ParabolicDescent AdelicSubgroupPoints ConstantTermAverage

set_option maxHeartbeats 1200000 in
/-- The masked parabolic kernel descends continuously to the actual rational
radical quotient and obeys the central and rational translation laws. -/
theorem parabolicDescent : ParabolicDescentStatement := by
  intro F _ _ G U _ _ _ j _ hG hsm hconn huni
    A V N Λ dq Γ Z P θ ω f s hP hΛ hN hconj hθP hθZ hω hωΓ hωZ hf hs S K
  let : IsAffineHom G.X.hom := isAffineHom_of_isAffine G.X.hom
  let : IsClosed (N : Set A) := isClosed_adelicPoints_range F G j
  let : CompactSpace (LeftCosetSpace Λ) :=
    compactSpace_rationalQuotient_range_unipotent F j hsm hconn huni
  let : BorelSpace (LeftCosetSpace Λ) := rationalQuotientBorelSpace F G V
  let : IsProbabilityMeasure dq := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V
  obtain ⟨C, hC, hfC⟩ := hf.support
  obtain ⟨hsum, hc⟩ := summable_continuous_rationalSum (s := s) (θ := θ) hP hω hf.continuous
    (fun _ _ hD hE => KernelFinitenessProof.finite_support hG hC hfC θ.continuous hD hE)
  have hval (x y : A) (n : N) : S x y (LeftCosetSpace.mk Λ n) =
      rationalSum P θ.toMulEquiv ω f s x y n.val :=
    quotientSum_mk (θ := θ.toMulEquiv) (fun r => hθP _ (hΛ r)) hs x y n
  have hS : Continuous (fun v : A × A × LeftCosetSpace Λ => S v.1 v.2.1 v.2.2) :=
    continuous_quotientSum (θ := θ) hval hc
  obtain ⟨hint, hK⟩ := compact_average dq (S := S) hS
  refine ⟨fun x y n => ⟨hsum x y n.val, hval x y n⟩, hS, hint, hK, ?_, ?_⟩
  · intro z w x y
    have hfZ (a : A) (ha : a ∈ Z) (g : A) : f (a * g) = f g := by
      simpa using hf.character ⟨a, ha⟩ g
    have heq : S (z.val * x) (w.val * y) = S x y := by
      funext q
      exact rationalSum_central (P := P) (s := s) (θ := θ.toMulEquiv)
        (RestrictionSplitCentre.canonicalSubgroup_le_center F G) hθZ hωZ hfZ z w x y
        (q.out : N).val
    change (∫ q, S (z.val * x) (w.val * y) q ∂dq) = ∫ q, S x y q ∂dq
    rw [heq]
  · intro t ht u hu hmask x y
    let l : P := ⟨u⁻¹, P.inv_mem hu⟩
    let a := conjEquiv F G V P hN l
    have ha (n : N) : a n ∈ Λ ↔ n ∈ Λ := by
      refine (mem_rationalSubgroup_conjEquiv_iff F G V P ⟨fun w hw => hΛ ⟨w, hw⟩, ?_⟩
        hN l n).symm
      intro g hg w hw
      obtain ⟨r, hr⟩ := hconj g hg ⟨w, hw⟩
      exact ⟨r.val, r.property, hr⟩
    let e := QuotientIntegration.quotientAutomorphism Λ a ha
    have he := measurePreserving_rationalQuotientAutomorphism F G V a ha
    have hchange : S (t * x) (u * y) = S x y ∘ e := by
      funext q
      obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
      change S (t * x) (u * y) (LeftCosetSpace.mk Λ n) = S x y (LeftCosetSpace.mk Λ (a n))
      rw [hval, hval]
      refine rationalSum_reindex (θ := θ.toMulEquiv) ht (hθP u hu) hmask x y (u * y)
        n.val (a n).val ?_ ?_
      · rw [map_mul, hωΓ u (hP hu), one_mul]
      · change n.val * (u * y) = u * (u⁻¹ * n.val * (u⁻¹)⁻¹ * y)
        rw [inv_inv, mul_assoc u⁻¹, mul_assoc u⁻¹, mul_inv_cancel_left, mul_assoc]
    change (∫ q, S (t * x) (u * y) q ∂dq) = ∫ q, S x y q ∂dq
    rw [hchange]
    exact he.integral_comp e.measurableEmbedding (S x y)

end Langlands.TraceFormula.GeometricKernel
