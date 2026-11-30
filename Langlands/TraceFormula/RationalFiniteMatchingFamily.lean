import Langlands.TraceFormula.FiniteBaseChangeLocalGroups
import Langlands.TraceFormula.RationalFinitePlaceTests
import Langlands.TraceFormula.SplitFiniteConcordance

/-! # The finite local factors away from the distinguished and cutoff places -/

noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 3900
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance {S : Type} [CommRing S] [TopologicalSpace S] (n : ℕ) :
    MeasurableSpace (GeneralLinear n S) := borel _
private local instance {S : Type} [CommRing S] [TopologicalSpace S] (n : ℕ) :
    BorelSpace (GeneralLinear n S) := ⟨rfl⟩

variable (K L : Type) [Field K] [Field L] [NumberField K]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ)

local notation "A" => fun v : FinitePlace K => FiniteCompletion K v
local notation "B" => fun v : FinitePlace K => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "GLA" => fun v : FinitePlace K => GeneralLinear (r + 1) (A v)
local notation "GLB" => fun v : FinitePlace K => GeneralLinear (r + 1) (B v)

private local instance (v : FinitePlace K) : Algebra (A v) (B v) :=
  LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : DecidableEq (FinitePlace K) := Classical.decEq _

/-- A coherent choice of finite Haar measures and concordant Schwartz
factors, with the prescribed split tensor and convolution at the cuspidal
place. At every other finite place the ordinary factor is nonnegative
and equals one at the localized rational norm. -/
def RationalFiniteMatchingFamilyStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (m : ℕ), IsCyclicAlgebra σ (m + 1) →
    ∀ (delta : GeneralLinear (r + 1) L) (gamma : GeneralLinear (r + 1) K),
    IsNormAssociated σ (m + 1) delta gamma → IsRegularSemisimple gamma →
    ∀ (vCusp : FinitePlace K) (split : B vCusp ≃ₐ[A vCusp] (Fin (m + 1) → A vCusp)),
    (∀ x, split (localGalois K L σ (.inr vCusp) x) = splitCyclicShift (A vCusp) (m + 1) (split x)) →
    ∀ (ρF : Measure (GLA vCusp)) [ρF.IsHaarMeasure]
      (ρE : Measure (GeneralLinear (r + 1) (Fin (m + 1) → A vCusp))) [ρE.IsHaarMeasure]
      (ψ : Fin (m + 1) → SchwartzBruhat (GLA vCusp)),
    AreConcordant (splitCyclicShift (A vCusp) (m + 1)) (m + 1) ρF ρE
      (splitTensor (fun i => (ψ i : GLA vCusp → ℂ))) (convolutionProduct ρF ψ) →
    ∃ (μF : ∀ v, Measure (GLA v)) (μE : ∀ v, Measure (GLB v))
      (f : ∀ v, SchwartzBruhat (GLA v)) (φ : ∀ v, SchwartzBruhat (GLB v)),
      (∀ v, (μF v).IsHaarMeasure ∧ (μE v).IsHaarMeasure) ∧
      (∀ v, AreConcordant (F := A v) (localGalois K L σ (.inr v)) (m + 1) (μF v) (μE v) (φ v) (f v)) ∧
      μF vCusp = ρF ∧ μE vCusp = finiteSplitHaar K L vCusp m (r + 1) split ρE ∧
      f vCusp = convolutionProduct ρF ψ ∧
      (φ vCusp : GLB vCusp → ℂ) =
        splitTensor (fun j => (ψ j : GLA vCusp → ℂ)) ∘ localSplitGLHomeomorph K L vCusp m (r + 1) split ∧
      ∀ v, v ≠ vCusp → (∀ x, 0 ≤ f v x) ∧
        f v (Matrix.GeneralLinearGroup.map (algebraMap K (A v)) gamma) = 1

theorem rationalFiniteMatchingFamily : RationalFiniteMatchingFamilyStatement K L r := by
  intro σ m hCyclic delta gamma hAssoc hReg vCusp split hShift ρF _ ρE _ ψ hMatch
  let : ∀ v, LocallyCompactSpace (GLA v) := fun v => (finiteBaseChangeLocalGroups K L v (r + 1)).2.1
  let : ∀ v, LocallyCompactSpace (GLB v) := fun v => (finiteBaseChangeLocalGroups K L v (r + 1)).2.2.2.2.1
  let baseHaar (v : FinitePlace K) : Measure (GLA v) := Measure.haar
  let upperHaar (v : FinitePlace K) : Measure (GLB v) := Measure.haar
  let : ∀ v, (baseHaar v).IsHaarMeasure := fun _ => inferInstanceAs Measure.haar.IsHaarMeasure
  let : ∀ v, (upperHaar v).IsHaarMeasure := fun _ => inferInstanceAs Measure.haar.IsHaarMeasure
  have hLocal (v : FinitePlace K) :=
    positiveConcordance_atRationalNorm K L σ (m + 1) r hCyclic delta gamma hAssoc hReg v
      (baseHaar v) (upperHaar v)
  choose gE gF hConcord hSign hValue using hLocal
  let ρB := finiteSplitHaar K L vCusp m (r + 1) split ρE
  obtain ⟨hB, _, hPull⟩ := splitFiniteConcordance K L vCusp m (r + 1) σ split hShift ρF ρE
  let : ValuativeRel (A vCusp) := (CompletionPadic.topologicalData vCusp).valuativeRel
  let : IsNonarchimedeanLocalField (A vCusp) := (CompletionPadic.topologicalData vCusp).localField
  let cuspE := finiteSplitTensor K L vCusp m (r + 1) split ψ
  let μF := Function.update baseHaar vCusp ρF
  let μE := Function.update upperHaar vCusp ρB
  let f := Function.update gF vCusp (convolutionProduct ρF ψ)
  let φ := Function.update gE vCusp cuspE
  have hCusp : AreConcordant (F := A vCusp) (localGalois K L σ (.inr vCusp)) (m + 1)
      ρF ρB cuspE (convolutionProduct ρF ψ) :=
    hPull _ _ hMatch
  refine ⟨μF, μE, f, φ, ?_, ?_, Function.update_self _ _ _, Function.update_self _ _ _,
    Function.update_self _ _ _, ?_, ?_⟩
  · intro v
    by_cases hv : v = vCusp
    · subst v
      simpa only [μF, μE, Function.update_self] using And.intro (inferInstanceAs ρF.IsHaarMeasure) hB
    · simpa only [μF, μE, Function.update_of_ne hv] using
        And.intro (inferInstanceAs (baseHaar v).IsHaarMeasure) (inferInstanceAs (upperHaar v).IsHaarMeasure)
  · intro v
    by_cases hv : v = vCusp
    · subst v
      simpa only [μF, μE, φ, f, Function.update_self] using hCusp
    · simpa only [μF, μE, φ, f, Function.update_of_ne hv] using hConcord v
  · dsimp only [φ]
    rw [Function.update_self]
    rfl
  · intro v hv
    simpa only [f, Function.update_of_ne hv] using And.intro (hSign v) (hValue v)

end Langlands.TraceFormula
