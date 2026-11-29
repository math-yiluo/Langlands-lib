import Langlands.TraceFormula.FinitePlaceOrbitIsolation
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.SplitMatchingHaar
import Langlands.BaseChange.SplitTensorCuspForm

/-! # Concordance in a split completed tensor algebra -/

noncomputable section

universe u

open MeasureTheory

namespace Langlands.TraceFormula

open Langlands.BaseChange Langlands.Global Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]
  [FiniteDimensional K L] (v : FinitePlace K) (m n : ℕ)

local notation "A" => FiniteCompletion K v
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "C" => Fin (m + 1) → A

private local instance : Algebra A B := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- Pull the split Haar measure back to the actual local algebra. -/
def finiteSplitHaar (c : B ≃ₐ[A] C) (ν : Measure (GeneralLinear n C)) :
    Measure (GeneralLinear n B) :=
  ν.map (localSplitGLHomeomorph K L v m n c).symm

/-- The pulled-back split tensor is a Schwartz test on the actual local group. -/
def finiteSplitTensor [ValuativeRel A] [IsNonarchimedeanLocalField A]
    (c : B ≃ₐ[A] C) (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear n A)) :
    SchwartzBruhat (GeneralLinear n B) :=
  Hecke.TestFunction.pullback (localSplitGLHomeomorph K L v m n c).toHomeomorph
    ⟨splitTensor fun i => (ψ i : GeneralLinear n A → ℂ), (splitTensorCuspForm A n (m + 1) ψ).1⟩

/-- The pulled-back tensor evaluates as the product in the split coordinates. -/
theorem finiteSplitTensor_apply [ValuativeRel A] [IsNonarchimedeanLocalField A]
    (c : B ≃ₐ[A] C) (ψ : Fin (m + 1) → SchwartzBruhat (GeneralLinear n A)) (x : GeneralLinear n B) :
    finiteSplitTensor K L v m n c ψ x =
      ∏ i, ψ i (splitGLCoordinates A n (m + 1) (localSplitGLHomeomorph K L v m n c x) i) := by
  simp only [finiteSplitTensor, Hecke.TestFunction.pullback_apply, splitGLCoordinates_apply]
  rfl

/-- A splitting that carries the local Galois action to the cyclic shift
transports concordance back to the actual completed tensor algebra, with
the Haar measure pulled back along the same splitting. -/
def SplitFiniteConcordanceStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (c : B ≃ₐ[A] C),
    (∀ y, c (localGalois K L σ (.inr v) y) = splitCyclicShift A (m + 1) (c y)) →
    ∀ (μ : Measure (GeneralLinear n A)) (ν : Measure (GeneralLinear n C)) [ν.IsHaarMeasure],
      let e := localSplitGLHomeomorph K L v m n c
      let νB := finiteSplitHaar K L v m n c ν
      νB.IsHaarMeasure ∧ νB.map e = ν ∧
      ∀ (φ : GeneralLinear n C → ℂ) (f : GeneralLinear n A → ℂ),
        AreConcordant (splitCyclicShift A (m + 1)) (m + 1) μ ν φ f →
        AreConcordant (F := A) (localGalois K L σ (.inr v)) (m + 1) μ νB (φ ∘ e) f

theorem splitFiniteConcordance : SplitFiniteConcordanceStatement K L v m n := by
  intro σ c hTwist μ ν _ e νB
  have hHaar : νB.IsHaarMeasure := e.symm.isHaarMeasure_map ν
  have hMap : νB.map e = ν := MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
  refine ⟨hHaar, hMap, fun φ f hMatch => ?_⟩
  let : IsModuleTopology A B := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  have hc : Continuous c.toRingEquiv := IsModuleTopology.continuous_of_linearMap c.toLinearMap
  have hc' : Continuous c.toRingEquiv.symm := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap
  let eA := generalLinearRingEquiv (n := n) (RingEquiv.refl A) continuous_id continuous_id
  have hId : (eA : GeneralLinear n A → GeneralLinear n A) = id := by
    funext x
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  have hMatch' : AreConcordant (splitCyclicShift A (m + 1)) (m + 1)
      (μ.map eA) (νB.map (generalLinearRingEquiv c.toRingEquiv hc hc')) φ f := by
    change AreConcordant (splitCyclicShift A (m + 1)) (m + 1) (μ.map eA) (νB.map e) φ f
    rw [hId, Measure.map_id, hMap]
    exact hMatch
  have h := areConcordant_pullback_ringEquiv (F := A) (E := B) (σ := localGalois K L σ (.inr v))
    (RingEquiv.refl A) c.toRingEquiv continuous_id continuous_id hc hc'
    (fun x => c.commutes x) hTwist
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap A B))
    (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap A C))
    μ νB φ f hMatch'
  change AreConcordant (F := A) (localGalois K L σ (.inr v)) (m + 1) μ νB (φ ∘ e) (f ∘ eA) at h
  rw [hId, Function.comp_id] at h
  exact h

end Langlands.TraceFormula
