import Langlands.TraceFormula.CyclicInductionRationalAuxiliaryPoint
import Langlands.TraceFormula.CyclicInductionRationalFiniteOrbitalTest

/-! # Completing a family of finite-place tests at a regular rational point -/

noncomputable section

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory
open Langlands.BaseChange Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.QuotientIntegration
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField TensorProduct FiniteExtension PlaceCompletion

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private local instance glMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _

private local instance glBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace K
set_option hygiene false in local notation "A[" p "]" => LocalBaseChangeAlgebra K L (Sum.inr p)
set_option hygiene false in local notation "G[" p "]" => GeneralLinear m (A[p])

section Local

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m : ℕ}

/-- Every compatible orbital quotient measure for the given upper ambient
measure gives a nonzero orbital integral at the localized rational point. -/
def HasNonzeroRationalTensorOrbitalIntegral (p : V) (x : GeneralLinear m L)
    (μH : Measure G[p]) (f : G[p] → ℂ) : Prop :=
  let r := localRational K L m (.inr p) x
  let C := twistedCentralizer (MonoidHom.id G[p]) r
  ∀ (μT : Measure C) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient C)), IsCompatible C μH μT ν → orbitalIntegral r ν f ≠ 0

omit [FiniteDimensional K L] in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unique-place tensor isomorphism sends an upper rational
localization to the ordinary completion of that rational matrix. -/
theorem uniquePlaceTensorGeneralLinearEquiv_localRational (p : V)
    (w : FinitePlacesAbove L p) (hw : ∀ q, q = w) (x : GeneralLinear m L) :
    uniquePlaceTensorGeneralLinearEquiv p w hw m (localRational K L m (.inr p) x) =
      Matrix.GeneralLinearGroup.map (algebraMap L (w.1.adicCompletion L)) x := by
  apply Units.ext
  apply Matrix.ext
  intro j k
  change tensorUniqueCompletion p w hw ((1 : p.adicCompletion K) ⊗ₜ[K] x.val j k) = _
  rw [tensorUniqueCompletion_tmul]
  simp

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Nonvanishing of a test in completion coordinates gives nonvanishing
of its pullback in tensor coordinates, with the original upper measure. -/
theorem hasNonzeroRationalTensorOrbitalIntegral_of_completion (p : V)
    (w : FinitePlacesAbove L p) (hw : ∀ q, q = w) (x : GeneralLinear m L)
    (μH : Measure G[p]) [μH.IsHaarMeasure] (f : SchwartzBruhat (FiniteLocalGL L m w.1))
    (hf : HasOrdinaryOrbitalNonvanishingAtCompletion f
      (Matrix.GeneralLinearGroup.map (algebraMap L (w.1.adicCompletion L)) x)) :
    HasNonzeroRationalTensorOrbitalIntegral p x μH
      (Hecke.TestFunction.pullback (uniquePlaceTensorGeneralLinearEquiv p w hw m).toHomeomorph f) := by
  let r := localRational K L m (.inr p) x
  let P := uniquePlaceTensorGeneralLinearEquiv p w hw m
  change HasOrdinaryOrbitalNonvanishingAtCompletion f _ at hf
  rw [← uniquePlaceTensorGeneralLinearEquiv_localRational p w hw x] at hf
  dsimp only [HasNonzeroRationalTensorOrbitalIntegral]
  intro μT _ _ ν hν
  let μH' := μH.map P
  let Q := WeightedOrbitalEquiv.centralizerEquiv P r
  let μT' := μT.map Q
  let ν' := ν.map (WeightedOrbitalEquiv.quotientEquiv P r)
  have : μH'.IsHaarMeasure := P.isHaarMeasure_map μH
  have : μT'.IsHaarMeasure := Q.isHaarMeasure_map μT
  have : μT'.IsMulRightInvariant := isMulRightInvariant_map Q μT
  have hν' := WeightedOrbitalEquiv.isCompatible_map P r μH μT ν hν
  have hnon := hf μH' μT' ν' hν'
  exact orbitalIntegral_map_quotientEquiv P r ν f ▸ hnon

end Local

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Retain prescribed finite factors at a rational point with regular
restriction, and fill in the remaining factors of a finite level by
matching tests with nonzero upper orbital integrals. Matching is imposed
at every place of the level other than the distinguished place. -/
def CyclicInductionFiniteTestCompletionStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (m d : ℕ), 0 < m →
    ∀ (b : Module.Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L → ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ d →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (x : GeneralLinear m L), IsRegularSemisimple (restrictionEmbedding b m x) →
    ∀ (p₀ : V) (S R : Finset V),
    ∀ (μG : ∀ p : V, Measure (FiniteLocalGL K (m * d) p)) [∀ p, (μG p).IsHaarMeasure]
      (μH : ∀ p : V, Measure G[p]) [∀ p, (μH p).IsHaarMeasure],
    (∀ p ∈ S, μH p (localUnitSet K L m (.inr p)) = 1) →
    let M (p : V) (φ : SchwartzBruhat (FiniteLocalGL K (m * d) p)) (f : SchwartzBruhat G[p]) :=
      AreWeightedTransferMatching
        (algebraRestrictionEmbedding (localBasis K L b (.inr p)) m)
        ((cyclicInductionPlaceCharacter χ hχ (.inr p)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr p)) (μG p) (μH p) ⇑φ ⇑f
    ∀ (f : ∀ p : V, SchwartzBruhat G[p]) (φ : ∀ p : V, SchwartzBruhat (FiniteLocalGL K (m * d) p)),
    (∀ p ∈ S, p ∈ R → HasNonzeroRationalTensorOrbitalIntegral p x (μH p) (f p)) →
    (∀ p ∈ S, p ∈ R → p ≠ p₀ → M p (φ p) (f p)) →
    ∃ (F : ∀ p : V, SchwartzBruhat G[p]) (Φ : ∀ p : V, SchwartzBruhat (FiniteLocalGL K (m * d) p)),
      (∀ p ∈ R, F p = f p ∧ Φ p = φ p) ∧
      (∀ p ∈ S, HasNonzeroRationalTensorOrbitalIntegral p x (μH p) (F p)) ∧
      (∀ p ∈ S, p ≠ p₀ → M p (Φ p) (F p))

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use the prescribed pair or finite-place transfer with prescribed
orbital nonvanishing at each member of the level. -/
theorem cyclicInductionFiniteTestCompletion :
    CyclicInductionFiniteTestCompletionStatement.{u} := by
  intro K L _ _ _ _ _ _ m d hm b χ hχ hnorm σ hσ e₀ he₀ hEig x hx p₀ S R μG _ μH _ hμ M f φ hf hφ
  classical
  have hex (p : V) : ∃ (F : SchwartzBruhat G[p]) (Φ : SchwartzBruhat (FiniteLocalGL K (m * d) p)),
      (p ∈ R → F = f p ∧ Φ = φ p) ∧
      (p ∈ S → HasNonzeroRationalTensorOrbitalIntegral p x (μH p) F) ∧
      (p ∈ S → p ≠ p₀ → M p Φ F) := by
    by_cases hp : p ∈ R
    · exact ⟨f p, φ p, fun _ => ⟨rfl, rfl⟩, fun hs => hf p hs hp, fun hs => hφ p hs hp⟩
    by_cases hs : p ∈ S
    · obtain ⟨Φ, F, _, hM, hF⟩ := cyclicInductionRationalFiniteOrbitalTest K L p m d hm b χ hχ hnorm
        σ hσ e₀ he₀ hEig x hx (μG p) (μH p) (hμ p hs)
      exact ⟨F, Φ, fun hp' => (hp hp').elim, fun _ => hF, fun _ _ => hM⟩
    · exact ⟨0, 0, fun hp' => (hp hp').elim, fun hs' => (hs hs').elim, fun hs' => (hs hs').elim⟩
  choose F Φ hF using hex
  exact ⟨F, Φ, fun p => (hF p).1, fun p => (hF p).2.1, fun p => (hF p).2.2⟩

end Langlands.TraceFormula
