import Langlands.TraceFormula.DivisionAlgebraTraceHaar
import Langlands.TraceFormula.RestrictedArchimedeanTrace
import Langlands.TraceFormula.GlobalizationTensor

/-! # Restricted summands in the matrix group and its division inner form -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 1700000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart

variable (E : Type) [Field E] [NumberField E] (r : ℕ)

local instance restrictedMatrixAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance restrictedMatrixSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "R" => canonicalL2RightAction E GLₙ centralSplitTorusCharacter
  (isConnectedReductive_generalLinear E (Fin (r + 1)))

local instance restrictedMatrixTotallyDisconnected (p : Langlands.Global.FinitePlace E) :
    TotallyDisconnectedSpace (PlaceGroupPoints E GLₙ (.inr p)) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

/-- The finite components of any adelic matrix point are integral almost everywhere. -/
theorem eventually_mem_integralOpenSubgroup (x : AdelicGroupPoints E GLₙ) :
    ∀ᶠ p : Langlands.Global.FinitePlace E in Filter.cofinite,
      atPlace E GLₙ (.inr p) x ∈ integralOpenSubgroup E r p := by
  let g := GeneralLinearGroupPoints.adelicHomeomorph E (r + 1) x
  refine (FiniteAdelicGL.eventually_localIntegral E (r + 1)
    (AdelicGL.finite E (r + 1) g)).mono ?_
  intro p hp
  change GlobalizationTensor.finiteComponent E (r + 1) p g ∈
    FiniteAdelicGL.localIntegral E (r + 1) p at hp
  rw [GlobalizationTensor.finiteComponent_adelicHomeomorph] at hp
  exact hp

/-- Apply restricted factorization with the spherical Haar measures on the matrix group. -/
theorem nonempty_generalLinearRestrictedTraceSummand
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E GLₙ))) [CompleteSpace P]
    (hP : IsIrreducibleSubrepresentation R P) :
    Nonempty (RestrictedTraceSummand (isConnectedReductive_generalLinear E (Fin (r + 1)))
      (integralOpenSubgroup E r) (isCompact_integralOpenSubgroup E r) (localHaar E r)
      (archimedeanChartHaar (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1))) P) :=
  nonempty_restrictedTraceSummand _ _ _ _ _ _ hfac
    (isUniformlyIntegral_glIntegralFamily E (r + 1)) (eventually_mem_integralOpenSubgroup E r)
    (Filter.Eventually.of_forall (localHaar_integralOpenSubgroup E r)) hP

section Division

variable {E r} {A : Type} [Ring A] [Algebra E A] [FiniteDimensional E A]
  {p₁ p₂ : Langlands.Global.FinitePlace E}
  {Δ₁ Δ₂ : Type} [Ring Δ₁] [Ring Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance restrictedLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance restrictedRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance restrictedLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance restrictedRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

local instance restrictedDivisionTotallyDisconnected (p : Langlands.Global.FinitePlace E) :
    TotallyDisconnectedSpace (PlaceGroupPoints E D (.inr p)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

/-- The local levels on the division side have mass one outside the exceptional set,
so restricted factorization also applies in the chosen division charts. -/
theorem nonempty_divisionRestrictedTraceSummand
    (hfac : GroupSchemeL2RestrictedTraceFactorizationStatement)
    (C : DivisionAlgebraTraceData A r p₁ p₂) (hD : IsConnectedReductive D)
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ)
    [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure E D))) [CompleteSpace P]
    (hP : IsIrreducibleSubrepresentation
      (canonicalL2RightAction E D centralSplitTorusCharacter hD) P) :
    Nonempty (RestrictedTraceSummand hD C.level C.compact (C.divisionTraceHaar t₁ t₂ ν₁ ν₂)
      (archimedeanChartHaar (finiteAlgebraInfiniteChart A C.infinite)) P) := by
  refine nonempty_restrictedTraceSummand _ _ _ _ _ _ hfac C.integral C.almostAll ?_ hP
  exact C.exceptional.eventually_cofinite_notMem.mono fun p hp =>
    (C.sphericalChart t₁ t₂ ν₁ ν₂ p hp).measure_subgroup

end Division

end Langlands.TraceFormula
