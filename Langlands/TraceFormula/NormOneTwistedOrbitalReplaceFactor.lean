import Langlands.TraceFormula.NormOneThreePlaceOrbital

/-! # Replacing one finite factor in a nonzero twisted orbital integral -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration AdelicGroupAutomorphism

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (v : Langlands.Global.FinitePlace K)
  (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i)

set_option hygiene false in
local notation "H" => normOneSubgroup K G

set_option hygiene false in
local notation "M" => PlaceGroupPoints K G (Sum.inr v)

variable (a : Aut G)

set_option hygiene false in
local notation "θ" => (normOneAut K a).toMonoidHom

set_option hygiene false in
local notation "θv" => G.affinePointsTarget a.asIso.hom (placeCompletion K (.inr v))

variable [MeasurableSpace M] [BorelSpace M]

/-- A nonzero local twisted orbital integral with compatible Haar normalizations. -/
def LocalTwistedOrbitalNonvanishingAt (x : M) (f : M → ℂ) : Prop :=
  ∃ (μv : Measure M) (_ : μv.IsHaarMeasure)
    (μCv : Measure (twistedCentralizer θv x))
    (_ : μCv.IsMulRightInvariant) (_ : IsFiniteMeasureOnCompacts μCv) (_ : μCv.IsOpenPosMeasure)
    (νv : Measure (LeftQuotient (twistedCentralizer θv x))),
    IsCompatible _ μv μCv νv ∧ twistedOrbitalIntegral θv x νv f ≠ 0

set_option maxRecDepth 3400 in
set_option maxHeartbeats 3800000 in
/-- A finite factor with nonzero local twisted orbital integral can replace an existing factor
of a test whose averaged global twisted orbital integral is nonzero. -/
theorem normOneTwistedOrbital_ne_zero_of_replaceFactor
    [(Measure.haar : Measure H).IsMulRightInvariant]
    (ha : i ≫ a.asIso.hom = i) (δ : H)
    (hcomm : ∀ x y : twistedCentralizer θ δ, x * y = y * x)
    (t b : M → ℂ) (w : AdelicGroupPoints K G → ℂ)
    (hw : ∀ z x, w (z * finitePlacePointInclusion K G v x) = w z)
    (ht : LocalTwistedOrbitalNonvanishingAt K G v a
      (normOneFinitePlaceProjection K G v δ) t)
    (μC : Measure (twistedCentralizer θ δ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
    let orbital (s : M → ℂ) := twistedOrbitalIntegral θ δ ν
      (normOnePositiveAverage K G T i ρ (fun x => s (atPlace K G (.inr v) x) * w x))
    orbital b ≠ 0 → orbital t ≠ 0 := by
  intro ρ orbital hb
  obtain ⟨μv, hμv, μCv, hCvR, hCvFin, hCvOpen, νv, hνv, hOv⟩ := ht
  have factorization := normOneFinitePlaceOrbital K G v T i hi I e hc
  obtain ⟨νj, μC', ν', _, _, _, hCFin', hCOpen', hR', hν', hFactor⟩ :=
    @factorization a ha δ hcomm (BaseChange.leftQuotientMeasurableSpace _)
      (BaseChange.leftQuotient_borelSpace _) (BaseChange.leftQuotientMeasurableSpace _)
      (BaseChange.leftQuotient_borelSpace _) μv hμv μCv hCvR hCvFin hCvOpen νv hνv
  let := hCFin'
  let := hCOpen'
  let := hR'
  have hscale (s : M → ℂ) :=
    twistedOrbitalIntegral_ne_zero_iff_of_isCompatible θ (normOneAut K a).continuous δ
      (Measure.haar : Measure H) hν hν'
      (normOnePositiveAverage K G T i ρ (fun x => s (atPlace K G (.inr v) x) * w x))
  have hb' := (hscale b).mp hb
  apply (hscale t).mpr
  dsimp only [ρ] at hb' ⊢
  rw [hFactor b w hw] at hb'
  rw [hFactor t w hw]
  exact mul_ne_zero hOv (right_ne_zero_of_mul hb')

omit [MeasurableSpace M] [BorelSpace M] in
set_option maxHeartbeats 1800000 in
/-- Replace factors at two distinct finite places, leaving the exterior fixed. -/
theorem normOneTwistedOrbital_ne_zero_of_replaceTwoFactors
    (w₀ w₁ : FinitePlace K) (hne : w₀ ≠ w₁)
    [MeasurableSpace (PlaceGroupPoints K G (.inr w₀))]
    [BorelSpace (PlaceGroupPoints K G (.inr w₀))]
    [MeasurableSpace (PlaceGroupPoints K G (.inr w₁))]
    [BorelSpace (PlaceGroupPoints K G (.inr w₁))]
    [(Measure.haar : Measure H).IsMulRightInvariant]
    (ha : i ≫ a.asIso.hom = i) (δ : H)
    (hcomm : ∀ x y : twistedCentralizer θ δ, x * y = y * x)
    (t₀ b₀ : PlaceGroupPoints K G (.inr w₀) → ℂ)
    (t₁ b₁ : PlaceGroupPoints K G (.inr w₁) → ℂ)
    (w : AdelicGroupPoints K G → ℂ)
    (hw₀ : ∀ z x, w (z * finitePlacePointInclusion K G w₀ x) = w z)
    (hw₁ : ∀ z x, w (z * finitePlacePointInclusion K G w₁ x) = w z)
    (ht₀ : LocalTwistedOrbitalNonvanishingAt K G w₀ a
      (normOneFinitePlaceProjection K G w₀ δ) t₀)
    (ht₁ : LocalTwistedOrbitalNonvanishingAt K G w₁ a
      (normOneFinitePlaceProjection K G w₁ δ) t₁)
    (μC : Measure (twistedCentralizer θ δ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hν : IsCompatible _ (Measure.haar : Measure H) μC ν) :
    let ρ := normalizedPositiveHaarMeasure K G T i hi I e hc
    let orbital (s₀ : PlaceGroupPoints K G (.inr w₀) → ℂ)
        (s₁ : PlaceGroupPoints K G (.inr w₁) → ℂ) := twistedOrbitalIntegral θ δ ν
      (normOnePositiveAverage K G T i ρ
        (fun z => s₀ (atPlace K G (.inr w₀) z) * (s₁ (atPlace K G (.inr w₁) z) * w z)))
    orbital b₀ b₁ ≠ 0 → orbital t₀ t₁ ≠ 0 := by
  intro ρ orbital hb
  have h₀ : orbital t₀ b₁ ≠ 0 :=
    normOneTwistedOrbital_ne_zero_of_replaceFactor K G w₀ T i hi I e hc a ha δ hcomm
      t₀ b₀ (fun z => b₁ (atPlace K G (.inr w₁) z) * w z)
      (fun z x => by rw [atPlace_mul_finitePlacePointInclusion_of_ne K G hne.symm, hw₀ z x])
      ht₀ μC ν hν hb
  have hf (s : PlaceGroupPoints K G (.inr w₁) → ℂ) :
      (fun z => s (atPlace K G (.inr w₁) z) * (t₀ (atPlace K G (.inr w₀) z) * w z)) =
        fun z => t₀ (atPlace K G (.inr w₀) z) * (s (atPlace K G (.inr w₁) z) * w z) :=
    funext fun z => mul_left_comm _ _ _
  have h₁ := normOneTwistedOrbital_ne_zero_of_replaceFactor K G w₁ T i hi I e hc a ha δ hcomm
    t₁ b₁ (fun z => t₀ (atPlace K G (.inr w₀) z) * w z)
    (fun z x => by rw [atPlace_mul_finitePlacePointInclusion_of_ne K G hne, hw₁ z x])
    ht₁ μC ν hν
  dsimp only at h₁
  rw [hf b₁, hf t₁] at h₁
  exact h₁ h₀

end Langlands.TraceFormula
