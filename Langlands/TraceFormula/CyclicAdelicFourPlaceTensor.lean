import Langlands.TraceFormula.CyclicAdelicConvolution
import Langlands.TraceFormula.CyclicRationalTestSelection

/-! # Pulled-back adelic tests with factors prescribed over four lower places

See `CyclicAdelicFourPlaceTensor.md`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NumberField CompactlySupported

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open Global.FunctionalEquationComparison GlobalizationTensor HarmonicAnalysis
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.QuotientIntegration
open AdelicGroupAutomorphism
open scoped FiniteExtension

universe u

section Rational

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- Simultaneously meet prescribed nonempty open sets at four distinct lower places. -/
theorem exists_rationalGL_mem_four_finite_places (n : ℕ)
    (v₀ v₁ v₂ v₃ : FinitePlace K) (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₀₃ : v₀ ≠ v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    {U₀ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₀)))}
    {U₁ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₁)))}
    {U₂ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₂)))}
    {U₃ : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v₃)))}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (h₃ : IsOpen U₃)
    (hn₀ : U₀.Nonempty) (hn₁ : U₁.Nonempty) (hn₂ : U₂.Nonempty) (hn₃ : U₃.Nonempty) :
    ∃ δ : GeneralLinear n L, upperRationalLocalGL K L n v₀ δ ∈ U₀ ∧
      upperRationalLocalGL K L n v₁ δ ∈ U₁ ∧ upperRationalLocalGL K L n v₂ δ ∈ U₂ ∧
      upperRationalLocalGL K L n v₃ δ ∈ U₃ := by
  classical
  let S : Finset (FinitePlace K) := {v₀, v₁, v₂, v₃}
  let U (v : FinitePlace K) : Set (GeneralLinear n (LocalBaseChangeAlgebra K L (.inr v))) :=
    if h : v = v₀ then h.symm ▸ U₀
    else if h : v = v₁ then h.symm ▸ U₁
    else if h : v = v₂ then h.symm ▸ U₂
    else if h : v = v₃ then h.symm ▸ U₃
    else Set.univ
  have hU₀ : U v₀ = U₀ := by
    dsimp only [U]
    rw [dite_eq_left rfl]
  have hU₁ : U v₁ = U₁ := by
    dsimp only [U]
    rw [dite_eq_right h₀₁.symm, dite_eq_left rfl]
  have hU₂ : U v₂ = U₂ := by
    dsimp only [U]
    rw [dite_eq_right h₀₂.symm, dite_eq_right h₁₂.symm, dite_eq_left rfl]
  have hU₃ : U v₃ = U₃ := by
    dsimp only [U]
    rw [dite_eq_right h₀₃.symm, dite_eq_right h₁₃.symm, dite_eq_right h₂₃.symm,
      dite_eq_left rfl]
  have hU (v : S) : IsOpen (U v.val) ∧ (U v.val).Nonempty := by
    obtain ⟨v, hv⟩ := v
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [hU₀]
      exact ⟨h₀, hn₀⟩
    · rw [hU₁]
      exact ⟨h₁, hn₁⟩
    · rw [hU₂]
      exact ⟨h₂, hn₂⟩
    · rw [hU₃]
      exact ⟨h₃, hn₃⟩
  obtain ⟨δ, hδ⟩ := (localTensorRationalDensity K L n S).exists_mem_open
    (isOpen_set_pi Set.finite_univ fun v _ => (hU v).1)
    (Set.univ_pi_nonempty_iff.mpr fun v => (hU v).2)
  have hm (v : FinitePlace K) (hv : v ∈ S) : upperRationalLocalGL K L n v δ ∈ U v :=
    hδ ⟨v, hv⟩ (Set.mem_univ _)
  rw [← hU₀, ← hU₁, ← hU₂, ← hU₃]
  exact ⟨δ, hm v₀ (by simp [S]), hm v₁ (by simp [S]), hm v₂ (by simp [S]),
    hm v₃ (by simp [S])⟩

variable (r : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "M[" p "]" => PlaceGroupPoints K W (Sum.inr p)
set_option hygiene false in
local notation "loc[" p "," t "]" =>
  atPlace K W (.inr p) (cyclicRationalNormOnePoint K L r t).val.val

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- A rational norm-one point can meet four prescribed open sets in the actual
local Weil groups. -/
theorem exists_cyclicRationalNormOnePoint_mem_four_finite_places
    (p₀ p₁ p₂ p₃ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    {U₀ : Set M[p₀]} {U₁ : Set M[p₁]} {U₂ : Set M[p₂]} {U₃ : Set M[p₃]}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (h₃ : IsOpen U₃)
    (hn₀ : U₀.Nonempty) (hn₁ : U₁.Nonempty) (hn₂ : U₂.Nonempty) (hn₃ : U₃.Nonempty) :
    ∃ t : GeneralLinear (r + 1) L, loc[p₀, t] ∈ U₀ ∧ loc[p₁, t] ∈ U₁ ∧ loc[p₂, t] ∈ U₂ ∧
      loc[p₃, t] ∈ U₃ := by
  let b (p : FinitePlace K) := localPointsHomeomorph K L (r + 1) (.inr p)
  obtain ⟨t, ht₀, ht₁, ht₂, ht₃⟩ := exists_rationalGL_mem_four_finite_places K L (r + 1)
    p₀ p₁ p₂ p₃ h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃
    ((b p₀).isOpenMap U₀ h₀) ((b p₁).isOpenMap U₁ h₁) ((b p₂).isOpenMap U₂ h₂)
    ((b p₃).isOpenMap U₃ h₃)
    (hn₀.image (b p₀)) (hn₁.image (b p₁)) (hn₂.image (b p₂)) (hn₃.image (b p₃))
  have key (p : FinitePlace K) (U : Set M[p])
      (ht : upperRationalLocalGL K L (r + 1) p t ∈ b p '' U) : loc[p, t] ∈ U := by
    obtain ⟨x, hx, hxt⟩ := ht
    have hl : b p (loc[p, t]) = upperRationalLocalGL K L (r + 1) p t :=
      localPointsEquiv_cyclicRationalNormOnePoint K L r p t
    exact (b p).injective (hl.trans hxt.symm) ▸ hx
  exact ⟨t, key p₀ U₀ ht₀, key p₁ U₁ ht₁, key p₂ U₂ ht₂, key p₃ U₃ ht₃⟩

end Rational

section Tensor

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (n : ℕ) (P : Finset (FinitePlace K)) (S : Finset (FinitePlace L))

local instance cyclicFourPlaceDecidableEq : DecidableEq (FinitePlace L) := Classical.decEq _

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
private theorem prod_fourPlaces (p₀ p₁ p₂ p₃ : FinitePlace K)
    (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (h₂₃ : p₂ ≠ p₃) (f : FinitePlace K → ℂ) :
    ∏ p ∈ ({p₀, p₁, p₂, p₃} : Finset (FinitePlace K)), f p = f p₀ * (f p₁ * (f p₂ * f p₃)) := by
  rw [Finset.prod_insert (by simp [h₀₁, h₀₂, h₀₃]), Finset.prod_insert (by simp [h₁₂, h₁₃]),
    Finset.prod_insert (by simp [h₂₃]), Finset.prod_singleton]

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L n

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- An upper adelic tensor with factors prescribed over four lower places
has the lower four-place factorization. -/
theorem archimedeanFiniteTensor_eq_fourPlaceTensor
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (p₀ p₁ p₂ p₃ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hP : P = {p₀, p₁, p₂, p₃}) (hS : finitePlacesOver P ⊆ S)
    (c : InfiniteAdelicGL L n → ℂ)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (g : AdelicGroupPoints K W) :
    archimedeanFiniteTensor L n c (finiteTest L n S
        (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g) =
      cyclicLowerTestFactor K L n p₀ (F p₀) (atPlace K W (.inr p₀) g) *
        (cyclicLowerTestFactor K L n p₁ (F p₁) (atPlace K W (.inr p₁) g) *
          (cyclicLowerTestFactor K L n p₂ (F p₂) (atPlace K W (.inr p₂) g) *
            (cyclicLowerTestFactor K L n p₃ (F p₃) (atPlace K W (.inr p₃) g) *
              cyclicTestExterior K L n P S c b (Φ g)))) := by
  let f (p : FinitePlace K) := ∏ w : FinitePlacesAbove L p,
    F p w (finiteComponent L n w.val (Φ g))
  rw [archimedeanFiniteTensor_extendUpperTests K L n P S hS]
  change (∏ p : P, f p.val) * _ = _
  rw [Finset.prod_coe_sort P f, hP, prod_fourPlaces K p₀ p₁ p₂ p₃ h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃]
  simp only [cyclicLowerTestFactor_atPlace K L n _ hL, f, mul_assoc]

set_option hygiene false in
local notation "H" => normOneSubgroup K W

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (a : Aut W)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **Four prescribed lower factors.** Let `δ` be a norm-one point with closed twisted orbit
and commutative twisted centralizer. Take upper factors over four distinct lower places
`p₀, p₁, p₂, p₃`, factors `b` at all upper places and an archimedean factor `c` with
nonnegative real part. Assume that the factors at `p₃` and the factors `b` are
characteristic-type functions equal to one at `δ`, that `δ` is integral outside `S`, and that
`c` has positive real part at `δ`. Let `f` and `f₀` be compactly supported tests given by `c`
and the finite tests of the family `F` and of its baseline family at `p₃`. If the lower factors
at `p₀`, `p₁` and `p₂` have nonzero local twisted orbital integrals at the components of `δ`,
then the twisted orbital integral at `δ` of the positive average of `f` is nonzero for every
compatible quotient measure. -/
theorem cyclicTensor_twistedOrbital_ne_zero_of_four
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    [(Measure.haar : Measure H).IsMulRightInvariant] (ha : i ≫ a.asIso.hom = i)
    (p₀ p₁ p₂ p₃ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hP : P = {p₀, p₁, p₂, p₃}) (hS : finitePlacesOver P ⊆ S)
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₀))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₀))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₁))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₁))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₂))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₂))]
    (δ : H) (hO : IsClosed (TwistedOrbit (normOneAut K a) δ))
    (hcomm : ∀ x y : twistedCentralizer (normOneAut K a).toMonoidHom δ, x * y = y * x)
    (hδS : ∀ w ∉ S, finiteComponent L n w (Φ δ) ∈ FiniteAdelicGL.localIntegral L n w)
    (c : InfiniteAdelicGL L n → ℂ) (hcnn : ∀ x, 0 ≤ (c x).re)
    (hcδ : 0 < (c (AdelicGL.infinite L n (Φ δ))).re)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (hb : ∀ w x, b w x = 0 ∨ b w x = 1) (hbδ : ∀ w, b w (finiteComponent L n w (Φ δ)) = 1)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (hF₃ : ∀ w x, F p₃ w x = 0 ∨ F p₃ w x = 1)
    (hF₃δ : ∀ w, F p₃ w (finiteComponent L n w.val (Φ δ)) = 1)
    (ht₀ : LocalTwistedOrbitalNonvanishingAt K W p₀ a
      (normOneFinitePlaceProjection K W p₀ δ) (cyclicLowerTestFactor K L n p₀ (F p₀)))
    (ht₁ : LocalTwistedOrbitalNonvanishingAt K W p₁ a
      (normOneFinitePlaceProjection K W p₁ δ) (cyclicLowerTestFactor K L n p₁ (F p₁)))
    (ht₂ : LocalTwistedOrbitalNonvanishingAt K W p₂ a
      (normOneFinitePlaceProjection K W p₂ δ) (cyclicLowerTestFactor K L n p₂ (F p₂)))
    (f f₀ : C_c(AdelicGroupPoints K W, ℂ))
    (hf : ∀ g, f g = archimedeanFiniteTensor L n c
      (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g))
    (hf₀ : ∀ g, f₀ g = archimedeanFiniteTensor L n c
      (finiteTest L n S (extendUpperTests K L n P
        (fun p => cyclicBaselineFamily K L n p₃ F b p.val) b)) (Φ g))
    (μC : Measure (twistedCentralizer (normOneAut K a).toMonoidHom δ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (twistedCentralizer (normOneAut K a).toMonoidHom δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    twistedOrbitalIntegral (normOneAut K a).toMonoidHom δ ν
      (normOnePositiveAverage K W T i (normalizedPositiveHaarMeasure K W T i hi I e hc) f) ≠ 0 := by
  classical
  let F₀ := cyclicBaselineFamily K L n p₃ F b
  have hF₀₃ : F₀ p₃ = F p₃ := funext fun w => by
    simp only [F₀, cyclicBaselineFamily, ↓reduceIte]
  -- the exterior carried through all three replacements
  let ext : AdelicGroupPoints K W → ℂ := fun z =>
    cyclicLowerTestFactor K L n p₃ (F p₃) (atPlace K W (.inr p₃) z) *
      cyclicTestExterior K L n P S c b (Φ z)
  have hp₀ : p₀ ∈ P := by rw [hP]; simp
  have hp₁ : p₁ ∈ P := by rw [hP]; simp
  have hp₂ : p₂ ∈ P := by rw [hP]; simp
  have hext₀ : ∀ z x, ext (z * finitePlacePointInclusion K W p₀ x) = ext z := by
    intro z x
    simp only [ext]
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₀₃.symm,
      cyclicTestExterior_mul_finitePlacePointInclusion K L n P S hL hS c b ⟨p₀, hp₀⟩ z x]
  have hext₁ : ∀ z x, ext (z * finitePlacePointInclusion K W p₁ x) = ext z := by
    intro z x
    simp only [ext]
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₁₃.symm,
      cyclicTestExterior_mul_finitePlacePointInclusion K L n P S hL hS c b ⟨p₁, hp₁⟩ z x]
  have hext₂ : ∀ z x, ext (z * finitePlacePointInclusion K W p₂ x) = ext z := by
    intro z x
    simp only [ext]
    rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₂₃.symm,
      cyclicTestExterior_mul_finitePlacePointInclusion K L n P S hL hS c b ⟨p₂, hp₂⟩ z x]
  -- both tests in four-place form
  have hform (F' : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p,
      SchwartzBruhat (FiniteLocalGL L n w.val)) (hF' : F' p₃ = F p₃)
      (f' : C_c(AdelicGroupPoints K W, ℂ))
      (hf' : ∀ g, f' g = archimedeanFiniteTensor L n c
        (finiteTest L n S (extendUpperTests K L n P (fun p => F' p.val) b)) (Φ g)) :
      (⇑f' : AdelicGroupPoints K W → ℂ) =
        fun z => cyclicLowerTestFactor K L n p₀ (F' p₀) (atPlace K W (.inr p₀) z) *
          (cyclicLowerTestFactor K L n p₁ (F' p₁) (atPlace K W (.inr p₁) z) *
            (cyclicLowerTestFactor K L n p₂ (F' p₂) (atPlace K W (.inr p₂) z) * ext z)) := by
    funext z
    rw [hf', archimedeanFiniteTensor_eq_fourPlaceTensor K L n P S hL p₀ p₁ p₂ p₃
      h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ hP hS c F' b z, hF']
  -- the baseline orbital integral is nonzero
  have hbinary : ∀ (p : P) w x, F₀ p.val w x = 0 ∨ F₀ p.val w x = 1 := by
    intro p w x
    simp only [F₀, cyclicBaselineFamily]
    split_ifs with h
    · subst h
      exact hF₃ w x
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
        exact hF₃δ w
      · exact hbδ _
    rw [hone, one_mul]
    exact hcδ
  have hbase := normOneTwistedOrbital_ne_zero_of_re_nonneg K W T i hi I e hc a δ hO f₀ hnn hpos
    μC ν hν
  rw [show (⇑f₀ : AdelicGroupPoints K W → ℂ) = _ from hform F₀ hF₀₃ f₀ hf₀] at hbase
  -- the three baseline and the three new lower factors
  let s₀ := cyclicLowerTestFactor K L n p₀ (F p₀)
  let s₁ := cyclicLowerTestFactor K L n p₁ (F p₁)
  let s₂ := cyclicLowerTestFactor K L n p₂ (F p₂)
  let b₀ := cyclicLowerTestFactor K L n p₀ (F₀ p₀)
  let b₁ := cyclicLowerTestFactor K L n p₁ (F₀ p₁)
  let b₂ := cyclicLowerTestFactor K L n p₂ (F₀ p₂)
  -- replace the factor at `p₂`
  have hperm (t : PlaceGroupPoints K W (.inr p₂) → ℂ) :
      (fun z => t (atPlace K W (.inr p₂) z) *
        (b₀ (atPlace K W (.inr p₀) z) * (b₁ (atPlace K W (.inr p₁) z) * ext z))) =
      fun z => b₀ (atPlace K W (.inr p₀) z) *
        (b₁ (atPlace K W (.inr p₁) z) * (t (atPlace K W (.inr p₂) z) * ext z)) :=
    funext fun z => by ring
  have hrep₂ := normOneTwistedOrbital_ne_zero_of_replaceFactor K W p₂ T i hi I e hc a ha δ
    hcomm s₂ b₂
    (fun z => b₀ (atPlace K W (.inr p₀) z) * (b₁ (atPlace K W (.inr p₁) z) * ext z))
    (fun z x => by
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₀₂,
        atPlace_mul_finitePlacePointInclusion_of_ne K W h₁₂, hext₂ z x])
    ht₂ μC ν hν
  dsimp only at hrep₂
  rw [hperm b₂, hperm s₂] at hrep₂
  have h₂ := hrep₂ hbase
  -- replace the factors at `p₀` and `p₁`
  have hrep := normOneTwistedOrbital_ne_zero_of_replaceTwoFactors K W T i hi I e hc a p₀ p₁ h₀₁
    ha δ hcomm s₀ b₀ s₁ b₁ (fun z => s₂ (atPlace K W (.inr p₂) z) * ext z)
    (fun z x => by
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₀₂.symm, hext₀ z x])
    (fun z x => by
      rw [atPlace_mul_finitePlacePointInclusion_of_ne K W h₁₂.symm, hext₁ z x])
    ht₀ ht₁ μC ν hν
  dsimp only at hrep
  rw [hform F rfl f hf]
  exact hrep h₂

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **Convolution form of the four-factor nonvanishing.** Under the hypotheses of
`cyclicTensor_twistedOrbital_ne_zero_of_four` without the archimedean factor, for kernels `α`,
`α'` with nonnegative real values, positive at `1` and at the archimedean component of `δ`,
there is a compact open subgroup `K'` of `GL_n(𝔸_{L,f})` such that the convolution, for the
Haar measure of the Weil group, of the pullbacks of `α ⊗ 1_{K'}` and `α' ⊗ b_F` is the pullback
of `c ⊗ b_F` for the archimedean convolution `c`, and its positive average has nonzero twisted
orbital integral at `δ` for every compatible quotient measure. Here `b_F` is the finite test with
the factors `F` over the four lower places and `b` elsewhere. -/
theorem exists_cyclicConvolution_twistedOrbital_ne_zero_of_four
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    [(Measure.haar : Measure H).IsMulRightInvariant] (ha : i ≫ a.asIso.hom = i)
    (p₀ p₁ p₂ p₃ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hP : P = {p₀, p₁, p₂, p₃}) (hS : finitePlacesOver P ⊆ S)
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₀))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₀))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₁))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₁))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₂))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₂))]
    (δ : H) (hO : IsClosed (TwistedOrbit (normOneAut K a) δ))
    (hcomm : ∀ x y : twistedCentralizer (normOneAut K a).toMonoidHom δ, x * y = y * x)
    (hδS : ∀ w ∉ S, finiteComponent L n w (Φ δ) ∈ FiniteAdelicGL.localIntegral L n w)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (hb : ∀ w x, b w x = 0 ∨ b w x = 1) (hbδ : ∀ w, b w (finiteComponent L n w (Φ δ)) = 1)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (hF₃ : ∀ w x, F p₃ w x = 0 ∨ F p₃ w x = 1)
    (hF₃δ : ∀ w, F p₃ w (finiteComponent L n w.val (Φ δ)) = 1)
    (ht₀ : LocalTwistedOrbitalNonvanishingAt K W p₀ a
      (normOneFinitePlaceProjection K W p₀ δ) (cyclicLowerTestFactor K L n p₀ (F p₀)))
    (ht₁ : LocalTwistedOrbitalNonvanishingAt K W p₁ a
      (normOneFinitePlaceProjection K W p₁ δ) (cyclicLowerTestFactor K L n p₁ (F p₁)))
    (ht₂ : LocalTwistedOrbitalNonvanishingAt K W p₂ a
      (normOneFinitePlaceProjection K W p₂ δ) (cyclicLowerTestFactor K L n p₂ (F p₂)))
    (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (hαnn : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α g))
    (hαpos : 0 < (ArchimedeanGL.kernelToContinuousMap L n α 1).re)
    (hα'nn : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α' g))
    (hα'pos : 0 < (ArchimedeanGL.kernelToContinuousMap L n α'
      (AdelicGL.infinite L n (Φ δ))).re) :
    ∃ (K' : OpenSubgroup (FiniteAdelicGL L n))
      (hK : IsCompact (K' : Set (FiniteAdelicGL L n))),
      (∀ g, cyclicConvolutionTest K L n Measure.haar
          (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK))
          (cyclicAdelicTensor K L n α'
            (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b))) g =
        archimedeanFiniteTensor L n (cyclicArchimedeanConvolution K L n Measure.haar K' α α')
          (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g)) ∧
      ∀ (μC : Measure (twistedCentralizer (normOneAut K a).toMonoidHom δ))
        [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (ν : Measure (LeftQuotient (twistedCentralizer (normOneAut K a).toMonoidHom δ))),
        IsCompatible _ (Measure.haar : Measure H) μC ν →
        twistedOrbitalIntegral (normOneAut K a).toMonoidHom δ ν
          (normOnePositiveAverage K W T i (normalizedPositiveHaarMeasure K W T i hi I e hc)
            (cyclicConvolutionTest K L n Measure.haar
              (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK))
              (cyclicAdelicTensor K L n α'
                (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b))))) ≠ 0 := by
  let bF := finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)
  let bF₀ := finiteTest L n S (extendUpperTests K L n P
    (fun p => cyclicBaselineFamily K L n p₃ F b p.val) b)
  obtain ⟨K₁, hK₁, hinv₁⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant L n bF
  obtain ⟨K₂, -, hinv₂⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant L n bF₀
  let K' := K₁ ⊓ K₂
  have hsub : (K' : Set (FiniteAdelicGL L n)) ⊆ K₁ := fun x hx => (OpenSubgroup.mem_inf.mp hx).1
  have hK' : IsCompact (K' : Set (FiniteAdelicGL L n)) :=
    hK₁.of_isClosed_subset K'.isClosed hsub
  let μG : Measure (AdelicGroupPoints K W) := Measure.haar
  let c := cyclicArchimedeanConvolution K L n μG K' α α'
  have hf : ∀ g, cyclicConvolutionTest K L n μG
      (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK'))
      (cyclicAdelicTensor K L n α' bF) g = archimedeanFiniteTensor L n c bF (Φ g) := fun g =>
    (cyclicConvolutionTest_apply K L n μG _ _ g).trans
      (convolution_cyclicAdelicTensor_subgroupIndicator K L n μG K' hK' bF
        (fun k hk => hinv₁ k (OpenSubgroup.mem_inf.mp hk).1) α α' g)
  have hf₀ : ∀ g, cyclicConvolutionTest K L n μG
      (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK'))
      (cyclicAdelicTensor K L n α' bF₀) g = archimedeanFiniteTensor L n c bF₀ (Φ g) := fun g =>
    (cyclicConvolutionTest_apply K L n μG _ _ g).trans
      (convolution_cyclicAdelicTensor_subgroupIndicator K L n μG K' hK' bF₀
        (fun k hk => hinv₂ k (OpenSubgroup.mem_inf.mp hk).2) α α' g)
  refine ⟨K', hK', hf, ?_⟩
  intro μC _ _ _ ν hν
  exact cyclicTensor_twistedOrbital_ne_zero_of_four K L n P S T i hi I e hc a hL ha p₀ p₁ p₂ p₃
    h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ hP hS δ hO hcomm hδS c
    (cyclicArchimedeanConvolution_re_nonneg K L n μG K' α α' hαnn hα'nn)
    (cyclicArchimedeanConvolution_re_pos K L n μG K' hK' α α' hαnn hα'nn _ hαpos hα'pos)
    b hb hbδ F hF₃ hF₃δ ht₀ ht₁ ht₂ _ _ hf hf₀ μC ν hν

end Tensor

end Langlands.TraceFormula
