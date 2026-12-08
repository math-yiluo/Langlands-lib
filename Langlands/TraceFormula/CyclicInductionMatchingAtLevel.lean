import Langlands.TraceFormula.CyclicInductionUniformTraceComparison
import Langlands.TraceFormula.CyclicInductionRationalData

/-! # Local transfer matching at an adelic level -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.BaseChange

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

attribute [local instance] generalLinearInductionMatchingIsAffine
  generalLinearInductionMatchingSmooth generalLinearInductionMatchingPlaceMeasurable
  generalLinearInductionMatchingPlaceBorel generalLinearInductionMatchingLocalMeasurable
  generalLinearInductionMatchingLocalBorel

set_option hygiene false in
local notation "GLₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)

set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)

set_option hygiene false in
local notation "emb[" i "]" => algebraRestrictionEmbedding
  (show Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) from
    b.baseChange (placeCompletion K i)) m

set_option hygiene false in
local notation "ωloc[" i "]" => ω.comp ((AdelicGroupPoints.ofPlace K Gₘₗ i).comp
  (MulEquiv.toMonoidHom (MulEquiv.symm (localGLEquiv K (m * l) i))))

set_option hygiene false in
local notation "rat[" i "]" => Units.map (show Matrix (Fin m) (Fin m) L →+*
    Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L i) from
  (Algebra.TensorProduct.includeRight :
    L →ₐ[K] placeCompletion K i ⊗[K] L).toRingHom.mapMatrix).toMonoidHom

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (l : ℕ) (b : Module.Basis (Fin l) K L) (m : ℕ)
  (ω : AdelicGroupPoints K Gₘₗ →* Circle)
  (μG : ∀ i : Place K, Measure (GeneralLinear (m * l) (placeCompletion K i)))
  (μH : ∀ i : Place K, Measure (GeneralLinear m (LocalBaseChangeAlgebra K L i)))
  (Δ : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ)

local notation "AH" => AdelicGroupPoints L Hₘ
local notation "AG" => AdelicGroupPoints K Gₘₗ
local notation "H₁" => normOneSubgroup L Hₘ
local notation "G₁" => normOneSubgroup K Gₘₗ
local notation "RH" => rationalNormOneSubgroup L Hₘ
local notation "RG" => rationalNormOneSubgroup K Gₘₗ

/-- Local transfer matching of the adelic tests at a finite level, with the integral tail
and a finite place at which both local factors have regular semisimple support after
restriction of scalars. -/
def CyclicInductionMatchingAtLevel (S : Finset (Place K)) (f : AH → ℂ) (φ : AG → ℂ) : Prop :=
  ∃ (φloc : ∀ i : Place K, GeneralLinear (m * l) (placeCompletion K i) → ℂ)
    (floc : ∀ i : Place K, GeneralLinear m (LocalBaseChangeAlgebra K L i) → ℂ),
    (∀ i ∈ S, Continuous (φloc i) ∧ HasCompactSupport (φloc i)) ∧
    (∀ i ∈ S, Continuous (floc i) ∧ HasCompactSupport (floc i)) ∧
    (∀ i ∈ S, AreWeightedTransferMatching emb[i] ωloc[i] (Δ i) (μG i) (μH i)
      (φloc i) (floc i)) ∧
    (∃ v₀ : Langlands.Global.FinitePlace K, (Sum.inr v₀ : Place K) ∈ S ∧
      (∀ g, φloc (.inr v₀) g ≠ 0 → IsRegularSemisimple g) ∧
      (∀ h, floc (.inr v₀) h ≠ 0 → IsRegularSemisimple (emb[.inr v₀] h))) ∧
    IsAdelicFactorization K S (fun i p => φloc i (localGLEquiv K (m * l) i p))
      (glIntegralFamily K (m * l)) φ ∧
    IsAdelicFactorization K S (fun i p => floc i (localPointsEquiv K L m i p))
      (localIntegralFamily K L m) (f ∘ weilAdelicComparison K L m)

/-- Padding with matching unit functions preserves matching on the full adelic tests. -/
theorem CyclicInductionMatchingAtLevel.of_subset {S S' : Finset (Place K)}
    (hinf : ∀ a : Langlands.Global.InfinitePlace K, (Sum.inl a : Place K) ∈ S)
    (hunit : ∀ v : Langlands.Global.FinitePlace K, (Sum.inr v : Place K) ∉ S →
      AreWeightedTransferMatching emb[.inr v] ωloc[.inr v] (Δ (.inr v)) (μG (.inr v))
        (μH (.inr v)) ((glUnitSet K (m * l) (.inr v)).indicator 1)
        ((localUnitSet K L m (.inr v)).indicator 1))
    (hSS' : S ⊆ S') {f : AH → ℂ} {φ : AG → ℂ}
    (h : CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S f φ) :
    CyclicInductionMatchingAtLevel K L l b m ω μG μH Δ S' f φ := by
  classical
  obtain ⟨φloc, floc, hφc, hfc, hmatch, ⟨v₀, hv₀S, hφv₀, hfv₀⟩, hφfac, hffac⟩ := h
  let φpad (i : Place K) := if i ∈ S then φloc i else (glUnitSet K (m * l) i).indicator 1
  let fpad (i : Place K) := if i ∈ S then floc i else (localUnitSet K L m i).indicator 1
  have hfin (i : Place K) (hi : i ∉ S) : ∃ v : Langlands.Global.FinitePlace K, i = .inr v := by
    cases i with
    | inl a => exact (hi (hinf a)).elim
    | inr v => exact ⟨v, rfl⟩
  refine ⟨φpad, fpad, ?_, ?_, ?_, ⟨v₀, hSS' hv₀S, ?_, ?_⟩, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [φpad, hi, ↓reduceIte] using hφc i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simp only [φpad, hi, ↓reduceIte]
      exact ⟨continuous_glUnitSet_indicator _ v, hasCompactSupport_glUnitSet_indicator _ v⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [fpad, hi, ↓reduceIte] using hfc i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simp only [fpad, hi, ↓reduceIte]
      exact ⟨continuous_localUnitSet_indicator _ v, hasCompactSupport_localUnitSet_indicator _ v⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa only [φpad, fpad, hi, ↓reduceIte] using hmatch i hi
    · obtain ⟨v, rfl⟩ := hfin i hi
      simpa only [φpad, fpad, hi, ↓reduceIte] using hunit v hi
  · simpa only [φpad, hv₀S, ↓reduceIte] using hφv₀
  · simpa only [fpad, hv₀S, ↓reduceIte] using hfv₀
  · refine hφfac.of_subset hSS' (fun i hi => ?_) (fun i _ hi => ?_)
    · funext p
      simp only [φpad, hi, ↓reduceIte]
    · obtain ⟨v, rfl⟩ := hfin i hi
      funext p
      simp only [φpad, hi, ↓reduceIte]
      exact congrFun (glUnitSet_indicator_comp (m * l) v) p
  · refine hffac.of_subset hSS' (fun i hi => ?_) (fun i _ hi => ?_)
    · funext p
      simp only [fpad, hi, ↓reduceIte]
    · obtain ⟨v, rfl⟩ := hfin i hi
      funext p
      simp only [fpad, hi, ↓reduceIte]
      exact congrFun (localUnitSet_indicator_comp m v) p

end Langlands.TraceFormula
