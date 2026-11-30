import Langlands.TraceFormula.CyclicAdelicTestTensor
import Langlands.TraceFormula.NormOneTwistedOrbitalReplaceFactor
import Langlands.TraceFormula.GlobalizationQuotientConvolution
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Nonzero twisted orbital integrals of adelic tests with prescribed lower factors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NumberField CompactlySupported

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration AdelicGroupAutomorphism
open Global.FunctionalEquationComparison GlobalizationTensor HarmonicAnalysis
open Global.AdelicFunctoriality

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Positive

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (a : Aut G)

set_option hygiene false in
local notation "H" => normOneSubgroup K G

/-- A compactly supported test with nonnegative real part, positive at a norm-one point
with closed twisted orbit, has nonzero twisted orbital integral of its positive average
there, for every compatible quotient measure. -/
theorem normOneTwistedOrbital_ne_zero_of_re_nonneg
    [(Measure.haar : Measure H).IsMulRightInvariant] (δ : H)
    (hO : IsClosed (TwistedOrbit (normOneAut K a) δ))
    (f : C_c(AdelicGroupPoints K G, ℂ)) (hnn : ∀ g, 0 ≤ (f g).re)
    (hpos : 0 < (f (δ : AdelicGroupPoints K G)).re)
    (μC : Measure (twistedCentralizer (normOneAut K a).toMonoidHom δ)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer (normOneAut K a).toMonoidHom δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    twistedOrbitalIntegral (normOneAut K a).toMonoidHom δ ν
      (normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc) f) ≠ 0 := by
  let φ := globalizationNormOneAverage K G T i hi I e hc f
  have hφ : (φ : H → ℂ) =
      normOnePositiveAverage K G T i (normalizedPositiveHaarMeasure K G T i hi I e hc) f := rfl
  rw [← hφ]
  let : SecondCountableTopology H := AdelicGroupPoints.normOneSecondCountableTopology K G
  let : LocallyCompactSpace H := AdelicGroupPoints.normOneLocallyCompactSpace K G
  let : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hint : Integrable (twistedOrbitFunction (normOneAut K a).toMonoidHom δ φ) ν :=
    @twistedOrbitFunction_integrable_of_isClosed H _ _ (normOneAut K a) δ _ _ _ _ hO
      (BaseChange.leftQuotientMeasurableSpace _) (BaseChange.leftQuotient_borelSpace _) ν
      hν.regular.toIsFiniteMeasureOnCompacts φ φ.continuous φ.hasCompactSupport
  refine twistedOrbitalIntegral_ne_zero_of_re_nonneg _ δ _ μC ν hν φ φ.continuous
    (normOneAut K a).continuous (fun x => ?_) ?_ hint
  · rw [hφ]
    exact normOnePositiveAverage_re_nonneg K G T i _ f hnn x
  · rw [hφ]
    exact normOnePositiveAverage_re_pos K G T i hi I e hc f hnn δ hpos

end Positive

section Binary

/-- A finite product of values in `{0, 1}` lies in `{0, 1}`. -/
theorem prod_eq_zero_or_eq_one {X : Type*} (s : Finset X) (f : X → ℂ)
    (h : ∀ j ∈ s, f j = 0 ∨ f j = 1) : ∏ j ∈ s, f j = 0 ∨ ∏ j ∈ s, f j = 1 := by
  classical
  by_cases h0 : ∃ j ∈ s, f j = 0
  · obtain ⟨j, hj, hj0⟩ := h0
    exact Or.inl (Finset.prod_eq_zero hj hj0)
  · push Not at h0
    exact Or.inr (Finset.prod_eq_one fun j hj => (h j hj).resolve_left (h0 j hj))

theorem mul_eq_zero_or_eq_one {x y : ℂ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

theorem re_mul_nonneg_of_eq_zero_or_eq_one {x z : ℂ} (hx : x = 0 ∨ x = 1) (hz : 0 ≤ z.re) :
    0 ≤ (z * x).re := by
  rcases hx with rfl | rfl
  · simp
  · simpa using hz

end Binary

section Cyclic

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (n : ℕ)

local instance : DecidableEq (FinitePlace L) := Classical.decEq _

theorem awayCharacteristic_eq_zero_or_eq_one (S : Finset (FinitePlace L))
    (x : FiniteAdelicGL.AwayRestrictedProduct L n (· ∈ S)) :
    awayCharacteristic L n S x = 0 ∨ awayCharacteristic L n S x = 1 := by
  classical
  change Set.indicator (↑(FiniteAdelicGL.awayIntegral L n (· ∈ S))) (fun _ => (1 : ℂ)) x = 0 ∨
    Set.indicator (↑(FiniteAdelicGL.awayIntegral L n (· ∈ S))) (fun _ => (1 : ℂ)) x = 1
  by_cases h : x ∈ (FiniteAdelicGL.awayIntegral L n (· ∈ S) : Set _)
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

variable (P : Finset (FinitePlace K)) (S : Finset (FinitePlace L))

omit [NumberField K] in
/-- Binary local factors and an archimedean factor with nonnegative real part give an
adelic function with nonnegative real part. -/
theorem archimedeanFiniteTensor_extendUpperTests_re_nonneg
    (c : InfiniteAdelicGL L n → ℂ) (hc : ∀ x, 0 ≤ (c x).re)
    (F : ∀ p : P, ∀ w : FinitePlacesAbove L p.val, SchwartzBruhat (FiniteLocalGL L n w.val))
    (hF : ∀ p w x, F p w x = 0 ∨ F p w x = 1)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (hb : ∀ w x, b w x = 0 ∨ b w x = 1) (g : AdelicGL L n) :
    0 ≤ (archimedeanFiniteTensor L n c (finiteTest L n S (extendUpperTests K L n P F b)) g).re := by
  change 0 ≤ (c (AdelicGL.infinite L n g) *
    ((∏ w : S, extendUpperTests K L n P F b w (finiteComponent L n w g)) *
      awayCharacteristic L n S (awayComponent L n S g))).re
  apply re_mul_nonneg_of_eq_zero_or_eq_one _ (hc _)
  refine mul_eq_zero_or_eq_one (prod_eq_zero_or_eq_one _ _ fun w _ => ?_)
    (awayCharacteristic_eq_zero_or_eq_one L n S _)
  unfold extendUpperTests
  split_ifs
  · exact hF _ _ _
  · exact hb _ _

/-- The family that keeps the factors over `p₂` and uses the exterior factors `b`
over every other lower place. -/
def cyclicBaselineFamily (p₂ : FinitePlace K)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w)) :
    ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val) :=
  fun p w => if p = p₂ then F p w else b w.val

variable [FiniteDimensional K L]

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L n
set_option hygiene false in
local notation "H" => normOneSubgroup K W

variable (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (a : Aut W)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **Three prescribed lower factors.** Let `δ` be a norm-one point with closed twisted orbit
and commutative twisted centralizer. Take upper factors over three distinct lower places
`p₀, p₁, p₂`, factors `b` at all upper places and an archimedean factor `c` with nonnegative
real part. Assume that the factors at `p₂` and the factors `b` are characteristic-type
functions equal to one at `δ`, that `δ` is integral outside `S`, and that `c` has positive
real part at `δ`. Let `f` and `f₀` be compactly supported tests given by `c` and the finite
tests of the family `F` and of its baseline family. If the lower factors at `p₀` and `p₁`
have nonzero local twisted orbital integrals at the components of `δ`, then the twisted
orbital integral at `δ` of the positive average of `f` is nonzero for every compatible
quotient measure. -/
theorem cyclicTensor_twistedOrbital_ne_zero
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    [(Measure.haar : Measure H).IsMulRightInvariant] (ha : i ≫ a.asIso.hom = i)
    (p₀ p₁ p₂ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    (hP : P = {p₀, p₁, p₂}) (hS : finitePlacesOver P ⊆ S)
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₀))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₀))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₁))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₁))]
    (δ : H) (hO : IsClosed (TwistedOrbit (normOneAut K a) δ))
    (hcomm : ∀ x y : twistedCentralizer (normOneAut K a).toMonoidHom δ, x * y = y * x)
    (hδS : ∀ w ∉ S, finiteComponent L n w (Φ δ) ∈ FiniteAdelicGL.localIntegral L n w)
    (c : InfiniteAdelicGL L n → ℂ) (hcnn : ∀ x, 0 ≤ (c x).re)
    (hcδ : 0 < (c (AdelicGL.infinite L n (Φ δ))).re)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (hb : ∀ w x, b w x = 0 ∨ b w x = 1) (hbδ : ∀ w, b w (finiteComponent L n w (Φ δ)) = 1)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (hF₂ : ∀ w x, F p₂ w x = 0 ∨ F p₂ w x = 1)
    (hF₂δ : ∀ w, F p₂ w (finiteComponent L n w.val (Φ δ)) = 1)
    (ht₀ : LocalTwistedOrbitalNonvanishingAt K W p₀ a
      (normOneFinitePlaceProjection K W p₀ δ) (cyclicLowerTestFactor K L n p₀ (F p₀)))
    (ht₁ : LocalTwistedOrbitalNonvanishingAt K W p₁ a
      (normOneFinitePlaceProjection K W p₁ δ) (cyclicLowerTestFactor K L n p₁ (F p₁)))
    (f f₀ : C_c(AdelicGroupPoints K W, ℂ))
    (hf : ∀ g, f g = archimedeanFiniteTensor L n c
      (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g))
    (hf₀ : ∀ g, f₀ g = archimedeanFiniteTensor L n c
      (finiteTest L n S (extendUpperTests K L n P
        (fun p => cyclicBaselineFamily K L n p₂ F b p.val) b)) (Φ g))
    (μC : Measure (twistedCentralizer (normOneAut K a).toMonoidHom δ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (twistedCentralizer (normOneAut K a).toMonoidHom δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    twistedOrbitalIntegral (normOneAut K a).toMonoidHom δ ν
      (normOnePositiveAverage K W T i (normalizedPositiveHaarMeasure K W T i hi I e hc) f) ≠ 0 := by
  classical
  let F₀ := cyclicBaselineFamily K L n p₂ F b
  have hF₀₂ : F₀ p₂ = F p₂ := funext fun w => by
    simp only [F₀, cyclicBaselineFamily, ↓reduceIte]
  -- the exterior carried through both replacements
  let ext : AdelicGroupPoints K W → ℂ := fun z =>
    cyclicLowerTestFactor K L n p₂ (F p₂) (atPlace K W (.inr p₂) z) *
      cyclicTestExterior K L n P S c b (Φ z)
  have hp₀ : p₀ ∈ P := hP ▸ Finset.mem_insert_self _ _
  have hp₁ : p₁ ∈ P := hP ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hext₀ : ∀ z x, ext (z * finitePlacePointInclusion K W p₀ x) = ext z := by
    intro z x
    simp only [ext]
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₀₂.symm,
      cyclicTestExterior_mul_finitePlacePointInclusion K L n P S hL hS c b ⟨p₀, hp₀⟩ z x]
  have hext₁ : ∀ z x, ext (z * finitePlacePointInclusion K W p₁ x) = ext z := by
    intro z x
    simp only [ext]
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₁₂.symm,
      cyclicTestExterior_mul_finitePlacePointInclusion K L n P S hL hS c b ⟨p₁, hp₁⟩ z x]
  -- both tests in three-place form
  have hform (F' : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p,
      SchwartzBruhat (FiniteLocalGL L n w.val)) (hF' : F' p₂ = F p₂)
      (f' : C_c(AdelicGroupPoints K W, ℂ))
      (hf' : ∀ g, f' g = archimedeanFiniteTensor L n c
        (finiteTest L n S (extendUpperTests K L n P (fun p => F' p.val) b)) (Φ g)) :
      (⇑f' : AdelicGroupPoints K W → ℂ) =
        fun z => cyclicLowerTestFactor K L n p₀ (F' p₀) (atPlace K W (.inr p₀) z) *
          (cyclicLowerTestFactor K L n p₁ (F' p₁) (atPlace K W (.inr p₁) z) * ext z) := by
    funext z
    rw [hf']
    have h := congrFun (archimedeanFiniteTensor_eq_threePlaceTensor K L n P S hL p₀ p₁ p₂
      h₀₁ h₀₂ h₁₂ hP hS c F' b) z
    rw [h, threePlaceTensor, hF']
  -- the baseline orbital integral is nonzero
  have hbinary : ∀ (p : P) w x, F₀ p.val w x = 0 ∨ F₀ p.val w x = 1 := by
    intro p w x
    simp only [F₀, cyclicBaselineFamily]
    split_ifs with h
    · subst h
      exact hF₂ w x
    · exact hb _ _
  have hnn : ∀ g, 0 ≤ (f₀ g).re := fun g => by
    rw [hf₀]
    exact archimedeanFiniteTensor_extendUpperTests_re_nonneg K L n P S c hcnn _ hbinary b hb _
  have hpos : 0 < (f₀ (δ : AdelicGroupPoints K W)).re := by
    rw [hf₀, archimedeanFiniteTensor_extendUpperTests K L n P S hS,
      cyclicTestExterior_eq_archimedean K L n P S c b _ hδS hbδ]
    have hone : (∏ p : P, ∏ w : FinitePlacesAbove L p.val,
        F₀ p.val w (finiteComponent L n w.val (Φ δ))) = 1 := by
      apply Finset.prod_eq_one
      intro p _
      apply Finset.prod_eq_one
      intro w _
      simp only [F₀, cyclicBaselineFamily]
      split_ifs with h
      · subst h
        exact hF₂δ w
      · exact hbδ _
    rw [hone, one_mul]
    exact hcδ
  have hbase := normOneTwistedOrbital_ne_zero_of_re_nonneg K W T i hi I e hc a δ hO f₀ hnn hpos
    μC ν hν
  rw [show (⇑f₀ : AdelicGroupPoints K W → ℂ) = _ from hform F₀ hF₀₂ f₀ hf₀] at hbase
  -- replace the factors at `p₀` and `p₁`
  have hrep := normOneTwistedOrbital_ne_zero_of_replaceTwoFactors K W T i hi I e hc a p₀ p₁ h₀₁
    ha δ hcomm (cyclicLowerTestFactor K L n p₀ (F p₀))
    (cyclicLowerTestFactor K L n p₀ (F₀ p₀))
    (cyclicLowerTestFactor K L n p₁ (F p₁))
    (cyclicLowerTestFactor K L n p₁ (F₀ p₁)) ext hext₀ hext₁ ht₀ ht₁ μC ν hν
  dsimp only at hrep
  rw [hform F rfl f hf]
  exact hrep hbase

end Cyclic

end Langlands.TraceFormula
