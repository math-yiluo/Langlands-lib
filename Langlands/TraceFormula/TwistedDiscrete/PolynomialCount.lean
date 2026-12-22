import Langlands.TraceFormula.TwistedDiscrete.LocalizedBessel
import Langlands.Global.AdelicQuotientHeightExhaustion

/-! # Counting projected eigenrows by concentration in height sublevels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported Pointwise InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Global
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Global.RepresentationGrowth
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ₀" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ₀
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Q₀" => CanonicalQuotient F G
variable {hG} {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {N : ℕ} {r : MatrixRepresentation G (Fin N)}

/-- Probability kernels of polynomial size in the frame balls at energy `R`.
The common compact set is independent of `R`. -/
def HasFrameKernels (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (U : OpenSubgroup Hf) : Prop :=
  ∃ V : Set H, IsCompact V ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ b : ℕ, ∀ R : ℝ, 1 ≤ R →
    ∃ δ : ℝ, Real.sqrt R * δ ≤ 1 / 4 ∧ ∃ f : C_c(H, ℝ), (∀ a, 0 ≤ f a) ∧
      (∫ a, f a ∂dg = 1) ∧ Function.support f ⊆ frameBall hs X U δ ∧
      tsupport f ⊆ V ∧ ∀ a, f a ≤ B * R ^ b

/-- Each unit discrete eigenrow in the cutoff has half its squared mass on
an image of an adelic height sublevel of polynomial radius. -/
def HalfMassAtHeight (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (U : OpenSubgroup Hf) (r : MatrixRepresentation G (Fin N)) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∃ c : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ s : ℂ, ‖s‖ ≤ R →
    ∀ y ∈ discreteEigenblock hs Y ρ U s, ‖y‖ = 1 →
      1 / 2 ≤ localizedMass (adelicQuotientHeightSublevel F G r Γ (L * R ^ c)) y

/-- For compact quotients a single height sublevel suffices at all energies. -/
theorem halfMassAtHeight_of_compact [CompactSpace Q₀] (hN : 0 < N) (hr : IsClosedSubgroup r) :
    HalfMassAtHeight hs X ρ U r := by
  obtain ⟨m, hm⟩ := exists_adelicQuotientHeightCompactExhaustion_superset F G r Γ hN hr
    (isCompact_univ (X := Q₀))
  have h : adelicQuotientHeightSublevel F G r Γ m = Set.univ := Set.eq_univ_of_univ_subset hm
  refine ⟨m, Nat.cast_nonneg _, 0, ?_⟩
  intro R _ s _ y _ hy
  rw [pow_zero, mul_one, h, localizedMass_univ, hy]
  norm_num

/-- Uniform control of overlaps through one compact set, even as the support shrinks. -/
theorem overlapMass_mono (hG : IsConnectedReductive G) {V W : Set H} (hV : V ⊆ W)
    (hW : IsCompact W) (x : H) : overlapMass hG V x ≤ overlapMass hG W x := by
  have hΓ := isClosed_canonicalRationalSubgroup F G centralSplitTorusCharacter hG
  let := canonicalSubgroupHaarMeasure_isHaarMeasure F G centralSplitTorusCharacter hG
  have hc : IsCompact (Subtype.val ⁻¹' ((fun a => x * a * x⁻¹) '' (W * W⁻¹)) : Set Γ) :=
    hΓ.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hW.mul hW.inv).image ((continuous_const.mul continuous_id).mul continuous_const))
  exact measureReal_mono (Set.preimage_mono (Set.image_mono
    (Set.mul_subset_mul hV (Set.inv_subset_inv.mpr hV)))) hc.measure_lt_top.ne

/-- The degree contributed by the support bound adds to the product of
the subgroup growth degree and the height exponent. -/
theorem AgreesOnNormOne.exists_eigenrowBound (ha : AgreesOnNormOne hG ρ)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hU : IsCompact (U : Set Hf))
    (hN : 0 < N) (hr : IsClosedSubgroup r) (hk : HasFrameKernels hs X U)
    (hl : HalfMassAtHeight hs (normOneTangent hs hG ∘ X) ρ U r) :
    ∃ (C : ℝ) (b : ℕ), EigenrowBound hs (normOneTangent hs hG ∘ X) ρ U C b := by
  let : IsFiniteMeasure μ₀ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : T2Space Q₀ := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : BorelSpace Q₀ := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  obtain ⟨V, hV, B, hB, b, hk⟩ := hk
  obtain ⟨L, hL, c, hl⟩ := hl
  obtain ⟨m, hm⟩ := canonicalSubgroupConjugateGrowth hG r hN hr
  obtain ⟨A, hA, hg⟩ := hm (V * V⁻¹) (hV.mul hV.inv)
  refine ⟨8 * (μ₀).real Set.univ * (B * (A * L ^ m)), b + c * m, ?_⟩
  intro R hR I _ e he heig
  have hR₀ := zero_le_one.trans hR
  obtain ⟨δ, hδ, f, hp, hi, hsupp, hfV, hfb⟩ := hk R hR
  let S : Set Q₀ := adelicQuotientHeightSublevel F G r Γ (L * R ^ c)
  have hS : IsCompact S := isCompact_adelicQuotientHeightSublevel F G r Γ hN hr _
  have hov (q : Q₀) (hq : q ∈ S) : ∃ x : H, LeftCosetSpace.mk Γ x = q ∧
      overlapMass hG (tsupport f) x ≤ A * (L * R ^ c) ^ m := by
    obtain ⟨x, hx, rfl⟩ := (mem_adelicQuotientHeightSublevel F G r Γ _ q).mp hq
    exact ⟨x, rfl, (overlapMass_mono hG hfV hV x).trans ((hg x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (one_le_adelicHeight F G r hN x)) hx m) hA))⟩
  have hmass (i : I) : 1 / 2 ≤ localizedMass S (e i) := by
    obtain ⟨s, hsR, hy⟩ := heig i
    exact hl R hR s hsR (e i) hy (he.norm_eq_one i)
  refine (ha.card_le hρ hU hδ f hp hi hsupp _ hfb S hS.isClosed.measurableSet _ hov he heig
    hmass).trans ?_
  calc
    _ ≤ 8 * (μ₀).real Set.univ * (B * R ^ b * (A * (L * R ^ c) ^ m)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.subset_univ S)) (by norm_num)) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring

local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.ofInfinite F G)

/-- Assemble the discrete spectrum at all compact open levels. -/
def AdaptedFrame.countedSpectrumOfHeight {K : Subgroup M} {J : Finset (Fin n)}
    (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (ha : AgreesOnNormOne hG ρ) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hc : ∀ y : E, Continuous fun a : M => ρ (ιi a) y)
    (hN : 0 < N) (hr : IsClosedSubgroup r)
    (hk : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → HasFrameKernels hs X U)
    (hl : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
      HalfMassAtHeight hs (normOneTangent hs hG ∘ X) ρ U r) : CountedDiscreteSpectrum hs ρ := by
  classical
  have hb (U : OpenSubgroup Hf) : ∃ (C : ℝ) (b : ℕ), IsCompact (U : Set Hf) →
      EigenrowBound hs (normOneTangent hs hG ∘ X) ρ U C b := by
    by_cases hu : IsCompact (U : Set Hf)
    · obtain ⟨C, b, hb⟩ := ha.exists_eigenrowBound hρ hu hN hr (hk U hu) (hl U hu)
      exact ⟨C, b, fun _ => hb⟩
    · exact ⟨0, 0, fun h => (hu h).elim⟩
  choose C b h using hb
  exact hX.countedSpectrum hG hK hρ hc C b h

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
