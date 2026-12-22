import Langlands.TraceFormula.GeometricKernel.Adelic
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.Global.AdelicRationalConjugateCountingAllPointsProof
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # A uniform bound for restricted rational sums of central averages -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "Γ" => rationalSubgroup F G

namespace KernelGrowthBound

/-- The norm-one projection of the product decomposition, as an endomorphism of `G(𝔸)`. -/
def projection (hG : IsConnectedReductive G) : A →* A :=
  (normOneSubgroup F G).subtype.comp (canonicalNormOneProjection hG)

theorem continuous_projection (hG : IsConnectedReductive G) :
    Continuous (projection hG) := by
  change Continuous (fun g : A => (((intrinsicNormOneDecomposition F G hG).symm g).2 : A))
  exact continuous_subtype_val.comp
    (continuous_snd.comp (intrinsicNormOneDecomposition F G hG).symm.continuous)

theorem projection_centre (hG : IsConnectedReductive G) (z : Z) :
    projection hG z.val = 1 := by
  obtain ⟨a, rfl⟩ := (positiveCentreEquiv F G hG).surjective z
  have he : intrinsicNormOneDecomposition F G hG (a, 1) =
      (positiveCentreEquiv F G hG a : A) := by
    rw [intrinsicNormOneDecomposition_apply, positiveCentreEquiv_coe]
    simp
  change (((intrinsicNormOneDecomposition F G hG).symm _).2 : A) = 1
  rw [← he, ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem projection_rational (hG : IsConnectedReductive G) (r : Γ) :
    projection hG r.val = r.val :=
  congrArg Subtype.val (canonicalNormOneProjection_coe hG
    ⟨r.val, rationalSubgroup_le_normOneSubgroup F G r.property⟩)

/-- Conjugation by `x` agrees with conjugation by its norm-one projection. -/
theorem conj_projection (hG : IsConnectedReductive G) (x k : A) :
    x * k * x⁻¹ = projection hG x * k * (projection hG x)⁻¹ := by
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG x
  have hc := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G a.property)
  generalize hp : projection hG x = p
  have hx : x = a.val * p := by rw [← hp]; exact ha
  rw [hx]
  calc a.val * p * k * (a.val * p)⁻¹ = (p * k * p⁻¹) * a.val * a.val⁻¹ := by
        rw [hc (p * k * p⁻¹)]; group
    _ = p * k * p⁻¹ := by group

/-- For each argument the central integration domain lies in a translate of one compact
subset of the centre, so the central integral is bounded by a fixed multiple of the
supremum of the test. -/
theorem norm_centralAverage_le (hG : IsConnectedReductive G) {C : Set A} (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : A → ℂ) (c : ℝ), Function.support h ⊆ C → (∀ g, ‖h g‖ ≤ c) →
      ∀ g, ‖centralAverage Z (positiveCentreHaarMeasure F G hG) h g‖ ≤ M * c := by
  obtain ⟨B, hB, hBC⟩ := CentralAverageProof.compact_multipliers (F := F) (G := G) hC C hC
  refine ⟨(positiveCentreHaarMeasure F G hG).real B, measureReal_nonneg, ?_⟩
  intro h c hs hc g
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 1)
  by_cases hex : ∃ z₀ : Z, z₀.val * g ∈ C
  · obtain ⟨z₀, hz₀⟩ := hex
    let B' : Set Z := (fun z => z₀⁻¹ * z) ⁻¹' B
    have hB'c : IsCompact B' := by
      have : B' = (fun z => z₀ * z) '' B := by
        ext z
        simp only [B', Set.mem_preimage, Set.mem_image]
        constructor
        · intro hz
          exact ⟨z₀⁻¹ * z, hz, by group⟩
        · rintro ⟨w, hw, rfl⟩
          simpa using hw
      rw [this]
      exact hB.image (continuous_const.mul continuous_id)
    have hsub : ∀ z : Z, z.val * g ∈ C → z ∈ B' := by
      intro z hz
      show z₀⁻¹ * z ∈ B
      apply hBC (z₀.val * g) hz₀
      have hcomm := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G z₀.property)
        z.val
      have : (z₀⁻¹ * z).val * (z₀.val * g) = z.val * g := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_assoc, ← mul_assoc z.val, hcomm]
        group
      rw [this]
      exact hz
    have hmeas : MeasurableSet B' := hB'c.isClosed.measurableSet
    have hμ : positiveCentreHaarMeasure F G hG B' = positiveCentreHaarMeasure F G hG B :=
      measure_preimage_mul (positiveCentreHaarMeasure F G hG) z₀⁻¹ B
    have hfin : positiveCentreHaarMeasure F G hG B ≠ ⊤ := hB.measure_lt_top.ne
    have hint : Integrable (B'.indicator (fun _ => c)) (positiveCentreHaarMeasure F G hG) :=
      (integrableOn_const (hμ.trans_ne hfin)).integrable_indicator hmeas
    calc ‖centralAverage Z (positiveCentreHaarMeasure F G hG) h g‖
        ≤ ∫ z, B'.indicator (fun _ => c) z ∂(positiveCentreHaarMeasure F G hG) := by
          refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun z => ?_)
          by_cases hz : z ∈ B'
          · rw [Set.indicator_of_mem hz]
            exact hc _
          · rw [Set.indicator_of_notMem hz]
            have : h (z.val * g) = 0 := by
              by_contra hne
              exact hz (hsub z (hs hne))
            rw [this, norm_zero]
      _ = (positiveCentreHaarMeasure F G hG).real B * c := by
          rw [integral_indicator_const c hmeas, smul_eq_mul, measureReal_def, measureReal_def,
            hμ]
  · have hzero : centralAverage Z (positiveCentreHaarMeasure F G hG) h g = 0 := by
      change ∫ z : Z, h (z.val * g) ∂(positiveCentreHaarMeasure F G hG) = 0
      have : (fun z : Z => h (z.val * g)) = fun _ => 0 := by
        funext z
        by_contra hne
        exact hex ⟨z, hs hne⟩
      rw [this, integral_zero]
    rw [hzero, norm_zero]
    exact mul_nonneg measureReal_nonneg hc0

end KernelGrowthBound

open KernelGrowthBound

/-- A pointwise bound for the restricted rational sums of central averages, uniform in the
restriction, the second argument, the automorphism and the test with given compact support.
The exponent comes from counting rational points in adelic conjugates of compact sets and
does not depend on the support. -/
theorem rationalSum_average_bound [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) {N : ℕ}
    (ρ : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hρ : IsClosedSubgroup ρ) :
    ∃ e : ℕ, ∀ C : Set A, IsCompact C → ∃ M : ℝ, 0 ≤ M ∧
      ∀ (θ : A ≃* A) (h : A → ℂ) (c : ℝ), Function.support h ⊆ C → (∀ g, ‖h g‖ ≤ c) →
        ∀ (s : Set A) (x y : A), ‖rationalSum Γ θ 1 (average hG h) s x y 1‖ ≤
          M * c * RepresentationGrowth.adelicHeight F G ρ x ^ e := by
  classical
  obtain ⟨e, he⟩ := adelicRationalConjugateCountingAllPoints F G N ρ hN hρ
  refine ⟨e, fun C hC => ?_⟩
  obtain ⟨M₁, hM₁, hM₁'⟩ := norm_centralAverage_le hG hC
  let K : Set A := projection hG '' (C * C⁻¹)
  have hK : IsCompact K := (hC.mul hC.inv).image (continuous_projection hG)
  obtain ⟨B, hB, hcount⟩ := he K hK
  refine ⟨M₁ * B, mul_nonneg hM₁ hB, ?_⟩
  intro θ h c hs hc s x y
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 1)
  have hH1 : 1 ≤ RepresentationGrowth.adelicHeight F G ρ x :=
    RepresentationGrowth.one_le_adelicHeight F G ρ hN x
  have hφ : rationalSum Γ θ 1 (average hG h) s x y 1 =
      ∑' p : Γ, s.indicator (fun d => average hG h (x⁻¹ * d * θ y)) p.val := by
    simp only [rationalSum, one_mul, MonoidHom.one_apply, Circle.coe_one]
  rw [hφ]
  set φ : Γ → ℂ := fun p => s.indicator (fun d => average hG h (x⁻¹ * d * θ y)) p.val
    with hφdef
  let S : Set Γ := {p | average hG h (x⁻¹ * p.val * θ y) ≠ 0}
  have hφS : ∀ p, p ∉ S → φ p = 0 := by
    intro p hp
    have hp' : average hG h (x⁻¹ * p.val * θ y) = 0 := by
      simpa [S] using hp
    simp only [φ, Set.indicator_apply]
    split_ifs
    · exact hp'
    · rfl
  have hφb : ∀ p, ‖φ p‖ ≤ M₁ * c := by
    intro p
    simp only [φ, Set.indicator_apply]
    split_ifs
    · exact hM₁' h c hs hc _
    · rw [norm_zero]
      exact mul_nonneg hM₁ hc0
  have hsupp : ∀ p ∈ S, ∃ z : Z, z.val * (x⁻¹ * p.val * θ y) ∈ C := by
    intro p hp
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hp
    exact ⟨z, hs hz⟩
  have hcard : S.Finite ∧
      (S.ncard : ℝ) ≤ B * RepresentationGrowth.adelicHeight F G ρ x ^ e := by
    rcases S.eq_empty_or_nonempty with hS | ⟨γ₀, hγ₀⟩
    · rw [hS]
      refine ⟨Set.finite_empty, ?_⟩
      simpa using mul_nonneg hB (pow_nonneg (zero_le_one.trans hH1) e)
    · obtain ⟨z₀, hz₀⟩ := hsupp γ₀ hγ₀
      let ψ : Γ → A := fun p => p.val * γ₀.val⁻¹
      have hψ : Function.Injective ψ := by
        intro p p' hpp
        exact Subtype.ext (mul_right_cancel hpp)
      obtain ⟨hPfin, hPcard⟩ := hcount x
      have hsubP : ψ '' S ⊆ (Γ : Set A) ∩ ((fun w => x * w * x⁻¹) '' K) := by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, hz⟩ := hsupp p hp
        refine ⟨Subgroup.mul_mem _ p.property (Subgroup.inv_mem _ γ₀.property), ?_⟩
        refine ⟨projection hG ((z.val * (x⁻¹ * p.val * θ y)) *
            (z₀.val * (x⁻¹ * γ₀.val * θ y))⁻¹),
          ⟨_, Set.mul_mem_mul hz (Set.inv_mem_inv.mpr hz₀), rfl⟩, ?_⟩
        show x * _ * x⁻¹ = p.val * γ₀.val⁻¹
        rw [conj_projection hG x]
        simp only [map_mul, map_inv, projection_centre, projection_rational]
        group
      have hfinS : S.Finite := Set.Finite.of_finite_image (hPfin.subset hsubP) hψ.injOn
      refine ⟨hfinS, ?_⟩
      calc (S.ncard : ℝ) = ((ψ '' S).ncard : ℝ) := by
            rw [Set.ncard_image_of_injective S hψ]
        _ ≤ (((Γ : Set A) ∩ ((fun w => x * w * x⁻¹) '' K)).ncard : ℝ) := by
            exact_mod_cast Set.ncard_le_ncard hsubP hPfin
        _ ≤ B * RepresentationGrowth.adelicHeight F G ρ x ^ e := hPcard
  rw [tsum_eq_sum (s := hcard.1.toFinset) (fun p hp => hφS p (by simpa using hp))]
  calc ‖∑ p ∈ hcard.1.toFinset, φ p‖ ≤ ∑ p ∈ hcard.1.toFinset, ‖φ p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ hcard.1.toFinset, M₁ * c := Finset.sum_le_sum fun p _ => hφb p
    _ = (S.ncard : ℝ) * (M₁ * c) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hcard.1]
    _ ≤ (B * RepresentationGrowth.adelicHeight F G ρ x ^ e) * (M₁ * c) :=
        mul_le_mul_of_nonneg_right hcard.2 (mul_nonneg hM₁ hc0)
    _ = M₁ * B * c * RepresentationGrowth.adelicHeight F G ρ x ^ e := by ring

end Langlands.TraceFormula.GeometricKernel.Adelic
