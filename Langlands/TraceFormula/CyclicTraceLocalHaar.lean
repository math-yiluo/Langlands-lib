import Langlands.TraceFormula.BaseChangeLocalTensorTest
import Langlands.Global.FiniteCompletionLocalField
import Langlands.Representation.RankinSelberg.Measures

/-! # Product-normalized local Haar measures for the cyclic trace comparison -/

noncomputable section

universe u

open MeasureTheory NumberField
open Langlands.Global hiding FinitePlace InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.RankinSelberg
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

/-- Haar measure on the actual finite local factor with integral subgroup of mass one. -/
def finiteIntegralHaar (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (v : Global.FinitePlace K) : Measure (GeneralLinear n (v.adicCompletion K)) :=
  normalizedCompactOpenHaar (Global.FiniteAdelicGL.localIntegral K n v)
    (Global.FiniteAdelicGL.isCompact_localIntegral K n v)

instance finiteIntegralHaar_isHaar (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (v : Global.FinitePlace K) : (finiteIntegralHaar K n v).IsHaarMeasure :=
  normalizedCompactOpenHaar_isHaar _ _

theorem finiteIntegralHaar_self (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (v : Global.FinitePlace K) : finiteIntegralHaar K n v
      (Langlands.GeneralLinearGroup.integralSubgroup (Fin n)
        (v.adicCompletionIntegers K).toSubring : Set (GeneralLinear n (v.adicCompletion K))) = 1 :=
  normalizedCompactOpenHaar_self _ _

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

section Finite

variable (v : Global.FinitePlace K)

local notation "E" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Q" => FinitePlacesAbove L v
local notation "H" => GeneralLinear n E
local notation "c" => finiteTensorGLCoordinates K L v n
set_option quotPrecheck false in
local notation "ν" => Measure.pi (fun q : Q ↦ finiteIntegralHaar L n q.1)

private local instance finiteHaarFactor_secondCountable (q : Q) :
    SecondCountableTopology (GeneralLinear n (q.1.adicCompletion L)) := by
  let := Global.FiniteCompletion.valuativeRel q.1
  let := Global.FiniteCompletion.isNonarchimedeanLocalField q.1
  exact LocalFieldTopology.generalLinear_secondCountableTopology (q.1.adicCompletion L) n

/-- Haar measure on the Weil-restricted finite local factor, transported from the
product of normalized Haar measures on the actual extension completions. -/
def finiteWeilProductHaar : Measure H := Measure.map (c).symm ν

instance finiteWeilProductHaar_isHaar : (finiteWeilProductHaar K L n v).IsHaarMeasure := by
  let : ∀ q : Q, LocallyCompactSpace (GeneralLinear n (q.1.adicCompletion L)) := by
    intro q
    let := Global.FiniteCompletion.valuativeRel q.1
    let := Global.FiniteCompletion.isNonarchimedeanLocalField q.1
    exact LocalFieldTopology.generalLinear_locallyCompactSpace (q.1.adicCompletion L) n
  let : (ν).IsHaarMeasure := Measure.pi.isHaarMeasure _
  exact (c).symm.isHaarMeasure_map ν

theorem finiteWeilProductHaar_map : (finiteWeilProductHaar K L n v).map c = ν :=
  MeasurableEquiv.map_map_symm (c).toHomeomorph.toMeasurableEquiv

theorem finiteWeilProductHaar_self : finiteWeilProductHaar K L n v
    (Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) : Set H) = 1 := by
  let S : Set H := Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v)
  let J := fun q : Q ↦
    (Global.FiniteAdelicGL.localIntegral L n q.1 : Set (GeneralLinear n (q.1.adicCompletion L)))
  let : ∀ q : Q, SigmaFinite (finiteIntegralHaar L n q.1) := by
    intro q
    let := Global.FiniteCompletion.valuativeRel q.1
    let := Global.FiniteCompletion.isNonarchimedeanLocalField q.1
    let := LocalFieldTopology.generalLinear_sigmaCompactSpace (q.1.adicCompletion L) n
    infer_instance
  have hpre : ((c).symm : (∀ q : Q, GeneralLinear n (q.1.adicCompletion L)) → H) ⁻¹' S =
      Set.pi Set.univ J := by
    ext x
    rw [Set.mem_preimage, Set.mem_pi]
    simp only [Set.mem_univ, true_implies]
    change (c).symm x ∈ Langlands.GeneralLinearGroup.integralSubgroup (Fin n) (localIntegers K L v) ↔ _
    refine (mem_integralSubgroup_localIntegers_iff K L v n ((c).symm x)).trans ?_
    apply forall_congr'
    intro q
    change Matrix.GeneralLinearGroup.map (finiteWeilCoefficient K L v q) ((c).symm x) ∈ _ ↔ _
    rw [← finiteWeilMatrixCoordinates_apply, ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hopen : IsOpen S := Langlands.GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_localIntegers K L v)
  have hm : Measurable ((c).symm : (∀ q : Q, GeneralLinear n (q.1.adicCompletion L)) → H) :=
    (c).symm.continuous.measurable
  change Measure.map (c).symm ν S = 1
  rw [Measure.map_apply hm hopen.measurableSet, hpre, Measure.pi_pi]
  exact Finset.prod_eq_one fun q _ ↦ finiteIntegralHaar_self L n q.1

end Finite

/-- Any prescribed infinite Haar choices extend to cyclic local Haar data with normalized
finite integral subgroups. The upper finite measures are products in the actual completion
coordinates. -/
def CyclicTraceLocalHaarStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (n : ℕ)
    (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    (μE : ∀ a : InfinitePlace K, Measure (GeneralLinear n (LocalBaseChangeAlgebra K L (.inl a)))),
    (∀ a, (μF a).IsHaarMeasure) → (∀ a, (μE a).IsHaarMeasure) →
    ∃ H : CyclicLocalHaarData K L n,
      (∀ a : InfinitePlace K, H.base (.inl a) = μF a ∧ H.upper (.inl a) = μE a) ∧
      (∀ v : Global.FinitePlace K, H.base (.inr v) = finiteIntegralHaar K n v ∧
        H.upper (.inr v) = finiteWeilProductHaar K L n v)

theorem cyclicTraceLocalHaar : CyclicTraceLocalHaarStatement.{u} := by
  intro K L _ _ _ _ _ _ n μF μE hF hE
  let F : (v : Global.Place K) → Measure (GeneralLinear n (placeCompletion K v))
    | .inl a => μF a
    | .inr v => finiteIntegralHaar K n v
  let E : (v : Global.Place K) → Measure (GeneralLinear n (LocalBaseChangeAlgebra K L v))
    | .inl a => μE a
    | .inr v => finiteWeilProductHaar K L n v
  have h₁ : ∀ v, (F v).IsHaarMeasure := fun v => by
    cases v with
    | inl a => exact hF a
    | inr v => exact finiteIntegralHaar_isHaar K n v
  have h₂ : ∀ v, (E v).IsHaarMeasure := fun v => by
    cases v with
    | inl a => exact hE a
    | inr v => exact finiteWeilProductHaar_isHaar K L n v
  exact ⟨⟨F, E, h₁, h₂⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

end Langlands.TraceFormula
