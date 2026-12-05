import Langlands.TraceFormula.WeightedNormOneOrbital
import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaProof
import Langlands.TraceFormula.SingleOrbitSimpleTrace
import Langlands.TraceFormula.AdelicRegularCentralizer

/-!
# The weighted simple trace formula for `GL_n` isolating one rational class

If every rational norm-one element with a conjugate on which the positive average `f¹` of
`f = f₁ ⋆ f₂` does not vanish is rationally conjugate to `r₀`, and the weight `ω` is trivial
on the centralizer of `r₀`, then the weighted simple trace formula
`generalLinearSimpleWeightedTraceFormula` reduces to one term: the trace of `R(f) ∘ M_ω` is the
covolume of the rational centralizer times the weighted orbital integral of `f¹` at `r₀`, for
every choice of compatible measures at `r₀` (`generalLinearWeightedSingleOrbitTrace`). The
weighted terms are rewritten as ordinary orbital integrals of one weight transfer along the
orbit of `r₀` (`weightedTerm_eq_transfer`), and `singleOrbitGeometricTrace` applies. See the
paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported ENNReal

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands Langlands.BaseChange
open Langlands.Analysis.OperatorIdeals

universe u

section Transfer

variable {H : Type*} [Group H]

open Classical in
/-- Under isolation of the orbit of `r₀`, each weighted geometric term at a rational element
`r` equals the ordinary orbital integral at `r` of the weight transfer of `f` along the orbit of
`r₀`. The weight `ω` is trivial on the rational subgroup `R` and on the centralizer of `r₀`. -/
theorem weightedTerm_eq_transfer (R : Subgroup H) (ω : H →* Circle) (hωR : ∀ y ∈ R, ω y = 1)
    (r₀ : H) (hω₀ : ∀ c ∈ twistedCentralizer (MonoidHom.id H) r₀, ω c = 1) (f : H → ℂ)
    (r : H) (hIso : (∃ x : H, f (x⁻¹ * r * x) ≠ 0) →
      IsTwistedConjugate R (MonoidHom.id H) r r₀)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) r))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) r))) (c : ℂ) :
    (if hω : ∀ c ∈ twistedCentralizer (MonoidHom.id H) r, ω c = 1 then
        c * weightedOrbitalIntegral ω r hω ν f else 0) =
      c * twistedOrbitalIntegral (MonoidHom.id H) r ν (weightTransfer ω r₀ f) := by
  by_cases hne : ∃ x : H, f (x⁻¹ * r * x) ≠ 0
  · obtain ⟨h, hh, hconj⟩ := hIso hne
    rw [MonoidHom.id_apply] at hconj
    have hωh : ω h = 1 := hωR h hh
    have hωr : ∀ c ∈ twistedCentralizer (MonoidHom.id H) r, ω c = 1 := by
      intro c hc
      have hc' : c⁻¹ * r * c = r := hc
      have hmem : h⁻¹ * c * h ∈ twistedCentralizer (MonoidHom.id H) r₀ := by
        rw [mem_twistedCentralizer, MonoidHom.id_apply, ← hconj]
        calc (h⁻¹ * c * h)⁻¹ * (h⁻¹ * r * h) * (h⁻¹ * c * h) = h⁻¹ * (c⁻¹ * r * c) * h := by
              group
          _ = h⁻¹ * r * h := by rw [hc']
      have h1 := hω₀ _ hmem
      rw [map_mul, map_mul, map_inv, hωh, inv_one, one_mul, mul_one] at h1
      exact h1
    split_ifs
    rw [weightedOrbitalIntegral_eq_twistedOrbitalIntegral]
    congr 1
    apply twistedOrbitalIntegral_congr_orbit
    intro x
    have hx : x⁻¹ * r * x = (h⁻¹ * x)⁻¹ * r₀ * (h⁻¹ * x) := by
      rw [← hconj]
      group
    rw [weightTransfer_conj ω r hωr, hx, weightTransfer_conj ω r₀ hω₀, map_mul, map_inv, hωh,
      inv_one, one_mul]
  · simp only [not_exists, not_not] at hne
    have hzero : twistedOrbitalIntegral (MonoidHom.id H) r ν (weightTransfer ω r₀ f) = 0 := by
      have h0 : twistedOrbitalIntegral (MonoidHom.id H) r ν (weightTransfer ω r₀ f) =
          twistedOrbitalIntegral (MonoidHom.id H) r ν (fun _ => 0) := by
        apply twistedOrbitalIntegral_congr_orbit
        intro x
        unfold weightTransfer
        split_ifs
        · rw [hne x, mul_zero]
        · rfl
      rw [h0]
      unfold twistedOrbitalIntegral
      have hz : twistedOrbitFunction (MonoidHom.id H) r (fun _ : H => (0 : ℂ)) = fun _ => 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => rfl
      rw [hz, integral_zero]
    rw [hzero, mul_zero]
    split_ifs with hω
    · have h0 : weightedOrbitalIntegral ω r hω ν f = 0 := by
        unfold weightedOrbitalIntegral
        have hfun : weightedOrbitFunction ω r hω f = fun _ => 0 := by
          funext q
          induction q using Quotient.inductionOn with
          | h x =>
            rw [weightedOrbitFunction_mk, hne x, mul_zero]
        rw [hfun, integral_zero]
      rw [h0, mul_zero]
    · rfl

end Transfer

local instance weightedSingleOrbitIsAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance weightedSingleOrbitSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Weighted single-orbit trace.** In the setting of `generalLinearSimpleWeightedTraceFormula`,
suppose that every rational norm-one element with a conjugate on which the positive average
`f¹` does not vanish is rationally conjugate to `r₀`, and that `ω` is trivial on the
centralizer of `r₀`. Then `R(f) ∘ M` is trace class and its trace is the covolume times the
weighted orbital integral of `f¹` at `r₀`, for every choice of compatible measures at `r₀`. -/
theorem generalLinearWeightedSingleOrbitTrace
    (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup K GLₙ)).IsMulRightInvariant]
    (ω : AdelicGroupPoints K GLₙ →* Circle) (hωc : Continuous ω)
    (hωΓ : ∀ g ∈ positiveRationalSubgroup K GLₙ T i, ω g = 1)
    (ωQ : PositiveRationalQuotient K GLₙ T i → ℂ)
    (hωQ : ∀ g : AdelicGroupPoints K GLₙ,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup K GLₙ T i) g) = (ω g : ℂ))
    (M : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K GLₙ T i) →L[ℂ]
      Lp ℂ 2 (positiveRationalQuotientHaarMeasure K GLₙ T i))
    (hM : ∀ φ : Lp ℂ 2 (positiveRationalQuotientHaarMeasure K GLₙ T i),
      (M φ : PositiveRationalQuotient K GLₙ T i → ℂ)
        =ᵐ[positiveRationalQuotientHaarMeasure K GLₙ T i] fun q => ωQ q * φ q)
    (f₁ f₂ : C_c(AdelicGroupPoints K GLₙ, ℂ))
    (hHS₁ : ∀ h₁ : Integrable f₁ (Measure.haar : Measure (AdelicGroupPoints K GLₙ)),
      IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K GLₙ hPD hG T i hi I e hc
        Measure.haar f₁ h₁))
    (hHS₂ : ∀ h₂ : Integrable f₂ (Measure.haar : Measure (AdelicGroupPoints K GLₙ)),
      IsHilbertSchmidt (fullAEL2CuspidalIntegratedAction K GLₙ hPD hG T i hi I e hc
        Measure.haar f₂ h₂))
    (hrad : ∀ (P : ProperRationalParabolic GLₙ) (x y : AdelicGroupPoints K GLₙ),
      ∫ m, f₂ (x * (m : AdelicGroupPoints K GLₙ) * y)
        ∂properParabolicHaarMeasure K GLₙ hPD hG P = 0)
    (v : Langlands.Global.FinitePlace K)
    (hell : ∀ g ∈ tsupport (fun g : AdelicGroupPoints K GLₙ =>
        ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂(Measure.haar : Measure (AdelicGroupPoints K GLₙ))),
      IsRegularElliptic (FiniteAdelicGL.localProjection K n v
        (AdelicGL.finite K n (GeneralLinearGroupPoints.adelicHomeomorph K n g))))
    (r₀ : rationalNormOneSubgroup K GLₙ)
    (hω₀ : ∀ c ∈ twistedCentralizer (MonoidHom.id (normOneSubgroup K GLₙ))
      (r₀ : normOneSubgroup K GLₙ), ω.comp (normOneSubgroup K GLₙ).subtype c = 1)
    (d₀ : TwistedGeometricMeasures (rationalNormOneSubgroup K GLₙ)
      (MonoidHom.id (normOneSubgroup K GLₙ)) (r₀ : normOneSubgroup K GLₙ) Measure.haar)
    (hIso : ∀ q : rationalNormOneSubgroup K GLₙ,
      (∃ x : normOneSubgroup K GLₙ,
        (∫ a, (∫ b, f₁ b * f₂ (b⁻¹ * (positivePointMap K GLₙ T i a *
          ((x⁻¹ * (q : normOneSubgroup K GLₙ) * x : normOneSubgroup K GLₙ) :
            AdelicGroupPoints K GLₙ))) ∂(Measure.haar : Measure (AdelicGroupPoints K GLₙ)))
          ∂normalizedPositiveHaarMeasure K GLₙ T i hi I e hc) ≠ 0) →
        IsTwistedConjugate (rationalNormOneSubgroup K GLₙ) (MonoidHom.id (normOneSubgroup K GLₙ))
          (q : normOneSubgroup K GLₙ) (r₀ : normOneSubgroup K GLₙ)) :
    let f : AdelicGroupPoints K GLₙ → ℂ := fun g =>
      ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂(Measure.haar : Measure (AdelicGroupPoints K GLₙ))
    let fOne : normOneSubgroup K GLₙ → ℂ := fun x =>
      ∫ a, f (positivePointMap K GLₙ T i a * (x : AdelicGroupPoints K GLₙ))
        ∂normalizedPositiveHaarMeasure K GLₙ T i hi I e hc
    ∃ h : Integrable f (Measure.haar : Measure (AdelicGroupPoints K GLₙ)),
      IsTraceClass ((haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar f h).comp M) ∧
      (weightedOrbitalIntegral (ω.comp (normOneSubgroup K GLₙ).subtype)
          (r₀ : normOneSubgroup K GLₙ) hω₀ d₀.orbital fOne ≠ 0 →
        d₀.rational Set.univ ≠ ⊤) ∧
      operatorTrace ((haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar f h).comp M) =
        ((d₀.rational Set.univ).toReal : ℂ) *
          weightedOrbitalIntegral (ω.comp (normOneSubgroup K GLₙ).subtype)
            (r₀ : normOneSubgroup K GLₙ) hω₀ d₀.orbital fOne := by
  classical
  intro f fOne
  have key := generalLinearSimpleWeightedTraceFormula K n hPD hG T i hi I e hc ω hωc hωΓ ωQ hωQ
    M hM f₁ f₂ hHS₁ hHS₂ hrad v hell
  obtain ⟨h, hTC, m, r, hDistinct, hReg, hCover, hSum⟩ := key
  refine ⟨h, hTC, ?_⟩
  let H := normOneSubgroup K GLₙ
  let R := rationalNormOneSubgroup K GLₙ
  let ω' : H →* Circle := ω.comp H.subtype
  let g : H → ℂ := weightTransfer ω' (r₀ : H) fOne
  let t := operatorTrace ((haarQuotientL2IntegratedAction K GLₙ T i hi I e hc Measure.haar f h).comp M)
  have hωR : ∀ y ∈ R, ω' y = 1 := by
    intro y hy
    apply hωΓ
    change (y : AdelicGroupPoints K GLₙ) ∈ imageSubgroup K T GLₙ i ⊔ rationalSubgroup K GLₙ
    exact Subgroup.mem_sup_right (rationalNormOneSubgroupInclusion K GLₙ ⟨y, hy⟩).property
  have hg_ne (x : H) (hx : g x ≠ 0) : fOne x ≠ 0 := by
    intro h0
    apply hx
    change weightTransfer ω' (r₀ : H) fOne x = 0
    unfold weightTransfer
    split_ifs
    · rw [h0, mul_zero]
    · rfl
  have hIso' (q : R) (hq : ∃ x : H, fOne (x⁻¹ * (q : H) * x) ≠ 0) :
      IsTwistedConjugate R (MonoidHom.id H) (q : H) (r₀ : H) := hIso q hq
  have hAvail (j : Fin m) : Nonempty (TwistedGeometricMeasures R (MonoidHom.id H) (r j : H)
      (Measure.haar : Measure H)) :=
    nonempty_twistedGeometricMeasures_of_commutative (isDiscrete_rationalNormOneSubgroup K GLₙ)
      continuous_id (generalLinearRegularCentralizerCommutative K n v (r j) (hReg j))
  have hBundled : ∀ d : ∀ j, TwistedGeometricMeasures R (MonoidHom.id H) (r j : H)
      (Measure.haar : Measure H), (∀ j, (d j).rational Set.univ ≠ ⊤) ∧ t = ∑ j, (d j).term g := by
    intro d
    let C (j : Fin m) := twistedCentralizer (MonoidHom.id H) (r j : H)
    let D (j : Fin m) := R.subgroupOf (C j)
    let μC : ∀ j, Measure (C j) := fun j => (d j).centralizer
    let : ∀ j, (μC j).IsMulRightInvariant := fun j => (d j).rightInvariant
    let : ∀ j, IsFiniteMeasureOnCompacts (μC j) := fun j => (d j).finiteOnCompacts
    let : ∀ j, (μC j).IsOpenPosMeasure := fun j => (d j).openPos
    have hh := hSum μC (fun j => (d j).orbital) (fun j => (d j).rational)
      (fun j => (d j).orbital_compatible) (fun j => (d j).rational_compatible)
    refine ⟨hh.1, hh.2.2.trans ?_⟩
    apply Finset.sum_congr rfl
    intro j _
    exact weightedTerm_eq_transfer R ω' hωR (r₀ : H) hω₀ fOne (r j : H)
      (fun hne => hIso' (r j) hne) (d j).orbital _
  have hres := singleOrbitGeometricTrace r₀ d₀ g t r hDistinct
    (fun q hq => by
      obtain ⟨x, hx⟩ := hq
      exact hCover q q.property ⟨x, hg_ne _ hx⟩)
    (fun q hq => by
      obtain ⟨x, hx⟩ := hq
      exact hIso' q ⟨x, hg_ne _ hx⟩)
    hAvail hBundled
  have hOI : twistedOrbitalIntegral (MonoidHom.id H) (r₀ : H) d₀.orbital g =
      weightedOrbitalIntegral ω' (r₀ : H) hω₀ d₀.orbital fOne :=
    (weightedOrbitalIntegral_eq_twistedOrbitalIntegral ω' (r₀ : H) hω₀ d₀.orbital fOne).symm
  refine ⟨fun hne => hres.1 (by rw [hOI]; exact hne), hres.2.trans ?_⟩
  unfold TwistedGeometricMeasures.term
  rw [hOI]

end Langlands.TraceFormula
