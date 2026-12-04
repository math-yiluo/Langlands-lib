import Langlands.TraceFormula.DivisionAlgebraMatchingTrace

/-! # Local Haar measures for the matching spectral expansions -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Hecke

variable {E : Type} [Field E] [NumberField E] {r : ℕ}
  {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance traceHaarGeneralLinearIsAffine (E : Type) [Field E] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of E)

local notation "P" => Langlands.Global.FinitePlace E
local notation "Mₚ" => fun p : P => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)
local notation "GLₚ" => fun p : P => PlaceGroupPoints E
  (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (Sum.inr p)
local notation "Hₚ" => fun p : P => Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r

local instance traceHaarMatrixMeasurable (p : P) : MeasurableSpace (Mₚ p) := borel _
local instance traceHaarMatrixBorel (p : P) : BorelSpace (Mₚ p) := ⟨rfl⟩

/-- The affine-points chart with the matrix completion model as its codomain. -/
abbrev matrixTraceChart (p : P) : GLₚ p ≃ₜ* Mₚ p :=
  localGLHomeomorph E (r + 1) (.inr p)

/-- Haar measure on the matrix model with the integral subgroup of mass one. -/
def matrixTraceHaar (E : Type) [Field E] [NumberField E] (r : ℕ)
    (p : Langlands.Global.FinitePlace E) :
    Measure (Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)) :=
  Measure.map (matrixTraceChart (r := r) p) (localHaar E r p)

instance matrixTraceHaar_isHaarMeasure (p : P) :
    (matrixTraceHaar E r p).IsHaarMeasure :=
  (matrixTraceChart (r := r) p).isHaarMeasure_map _

theorem measurePreserving_matrixTraceHaar (p : P) :
    MeasurePreserving (matrixTraceChart (r := r) p) (localHaar E r p)
      (matrixTraceHaar E r p) :=
  ⟨(matrixTraceChart (r := r) p).continuous.measurable, rfl⟩

section Division

variable {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]

local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "Dₚ" => fun p : P => PlaceGroupPoints E D (Sum.inr p)

namespace DivisionAlgebraTraceData

variable (C : DivisionAlgebraTraceData A r p₁ p₂)

theorem ne_left_of_notMem {p : P} (hp : p ∉ C.exceptional) : p ≠ p₁ :=
  fun h => hp (h.symm ▸ C.left_mem)

theorem ne_right_of_notMem {p : P} (hp : p ∉ C.exceptional) : p ≠ p₂ :=
  fun h => hp (h.symm ▸ C.right_mem)

open FiniteAlgebraUnits.PlaceChart

variable {Δ₁ Δ₂ : Type} [Ring Δ₁] [Ring Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]

local instance traceHaarLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance traceHaarRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance traceHaarLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance traceHaarRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ)

/-- Pull back the matching measures at the division places and the spherical measures
through the matrix charts at the split places. -/
def divisionTraceHaar (p : P) : Measure (Dₚ p) :=
  withDistinguishedFactors (B := fun q : P => Measure (Dₚ q))
    (Measure.map (placeChart A p₁ t₁).symm ν₁)
    (Measure.map (placeChart A p₂ t₂).symm ν₂)
    (fun q h₁ h₂ => FiniteAlgebraUnits.PlaceChart.localHaar A q r (C.split q h₁ h₂)) p

theorem divisionTraceHaar_left :
    C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p₁ = Measure.map (placeChart A p₁ t₁).symm ν₁ :=
  withDistinguishedFactors_left _ _ _

theorem divisionTraceHaar_right (hne : p₁ ≠ p₂) :
    C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p₂ = Measure.map (placeChart A p₂ t₂).symm ν₂ :=
  withDistinguishedFactors_right _ _ _ hne.symm

theorem divisionTraceHaar_split (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p =
      FiniteAlgebraUnits.PlaceChart.localHaar A p r (C.split p h₁ h₂) :=
  withDistinguishedFactors_other _ _ _ h₁ h₂

instance divisionTraceHaar_isHaarMeasure [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]
    [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure] (p : P) :
    (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p).IsHaarMeasure := by
  by_cases h₁ : p = p₁
  · subst p
    rw [C.divisionTraceHaar_left]
    exact (placeChart A p₁ t₁).symm.isHaarMeasure_map _
  by_cases h₂ : p = p₂
  · subst p
    rw [C.divisionTraceHaar_right t₁ t₂ ν₁ ν₂ (Ne.symm h₁)]
    exact (placeChart A p₂ t₂).symm.isHaarMeasure_map _
  rw [C.divisionTraceHaar_split t₁ t₂ ν₁ ν₂ p h₁ h₂]
  infer_instance

theorem measurePreserving_divisionTraceHaar_left :
    MeasurePreserving (placeChart A p₁ t₁) (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p₁) ν₁ := by
  rw [C.divisionTraceHaar_left]
  exact ⟨(placeChart A p₁ t₁).continuous.measurable,
    MeasurableEquiv.map_map_symm (placeChart A p₁ t₁).toHomeomorph.toMeasurableEquiv⟩

theorem measurePreserving_divisionTraceHaar_right (hne : p₁ ≠ p₂) :
    MeasurePreserving (placeChart A p₂ t₂) (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p₂) ν₂ := by
  rw [C.divisionTraceHaar_right t₁ t₂ ν₁ ν₂ hne]
  exact ⟨(placeChart A p₂ t₂).continuous.measurable,
    MeasurableEquiv.map_map_symm (placeChart A p₂ t₂).toHomeomorph.toMeasurableEquiv⟩

/-- Outside the exceptional set, the comparison's subgroup and local Haar measure
are the pullbacks of the spherical subgroup and its normalized measure. -/
def sphericalChart (p : P) (hp : p ∉ C.exceptional) :
    SphericalTraceChart p r (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p) (C.level p) where
  chart := splitChart A p r (C.split p (C.ne_left_of_notMem hp) (C.ne_right_of_notMem hp))
  measurePreserving := by
    rw [C.divisionTraceHaar_split t₁ t₂ ν₁ ν₂ p
      (C.ne_left_of_notMem hp) (C.ne_right_of_notMem hp)]
    exact measurePreserving_splitChart A p r _
  mem_iff g := by
    change g ∈ (C.level p).toSubgroup ↔ _
    rw [C.level_split p (C.ne_left_of_notMem hp) (C.ne_right_of_notMem hp) hp]
    exact mem_integralOpenSubgroup_iff A p r _ g

theorem pullback_sphericalMatrixTest [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]
    [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]
    (p : P) (hp : p ∉ C.exceptional) (a : Hₚ p) :
    TestFunction.pullback
      (matrixChart A p r (C.split p (C.ne_left_of_notMem hp) (C.ne_right_of_notMem hp))).toHomeomorph
      (sphericalMatrixTest a) =
    Character.cornerTest _ _ (C.compact p)
      ((C.sphericalChart t₁ t₂ ν₁ ν₂ p hp).pullback (C.compact p) a) := by
  apply Langlands.Hecke.TestFunction.ext
  intro x
  rw [TestFunction.pullback_apply, sphericalMatrixTest_apply]
  change _ = (C.sphericalChart t₁ t₂ ν₁ ν₂ p hp).pullback (C.compact p) a x
  rw [SphericalTraceChart.pullback_apply]
  rfl

end DivisionAlgebraTraceData

end Division

end Langlands.TraceFormula
