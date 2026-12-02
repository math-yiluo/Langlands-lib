import Langlands.TraceFormula.BaseChangeFiniteIntegralTopology
import Langlands.TraceFormula.CofiniteUnitConcordance
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.BaseChange.PositiveRegularConcordance

/-! # The remaining finite factors for a rational norm pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexOrder NumberField

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.BaseChange

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (Langlands.GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (Langlands.GeneralLinear n R) := ⟨rfl⟩

private local instance (K : Type u) [Field K] (n : ℕ) : IsAffine (cyclicBaseGroup K n).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type u) [Field K] (n : ℕ) : Smooth (cyclicBaseGroup K n).X.hom :=
  GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

private local instance (v : FinitePlace K) : Algebra (FiniteCompletion K v)
    (LocalBaseChangeAlgebra K L (.inr v)) := LocalBaseChangeAlgebra.algebra K L (.inr v)

set_option hygiene false in
local notation "A" => FiniteCompletion K v
set_option hygiene false in
local notation "B" => LocalBaseChangeAlgebra K L (Sum.inr v)
set_option hygiene false in
local notation "G₀" => cyclicBaseGroup K (r + 1)
set_option hygiene false in
local notation "W" => cyclicWeilGroup K L (r + 1)
set_option hygiene false in
local notation "GLA" => Langlands.GeneralLinear (r + 1) A
set_option hygiene false in
local notation "GLB" => Langlands.GeneralLinear (r + 1) B

omit [NumberField L] in
/-- At a finite place, a regular rational norm pair admits matching local
Schwartz tests with a nonnegative lower test equal to one at the localized norm. -/
theorem positiveConcordance_atRationalNorm (σ : L ≃ₐ[K] L) (degree r : ℕ)
    (hCyclic : IsCyclicAlgebra σ degree)
    (delta : Langlands.GeneralLinear (r + 1) L) (gamma : Langlands.GeneralLinear (r + 1) K)
    (hAssoc : IsNormAssociated σ degree delta gamma) (hRegular : IsRegularSemisimple gamma)
    (v : FinitePlace K) (baseHaar : Measure GLA) [baseHaar.IsHaarMeasure] (upperHaar : Measure GLB) [upperHaar.IsHaarMeasure] :
    ∃ (upperTest : SchwartzBruhat GLB) (f : SchwartzBruhat GLA),
      AreConcordant (F := A) (localGalois K L σ (.inr v)) degree baseHaar upperHaar upperTest f ∧
      (∀ x, 0 ≤ f x) ∧ f (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma) = 1 := by
  let : ValuativeRel A := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField A := (CompletionPadic.topologicalData v).localField
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let : IsModuleTopology A B := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let gammaLocal : GLA := Matrix.GeneralLinearGroup.map (algebraMap K A) gamma
  have hReg : IsRegularSemisimple gammaLocal := by
    change (gamma.val.map (algebraMap K A)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hRegular.map
  have hNorm : IsNorm (localGalois K L σ (.inr v)) degree gammaLocal :=
    ⟨_, localize_normAssociated K L σ degree (r + 1) (.inr v) delta gamma hAssoc⟩
  obtain ⟨upperTest, f, _, _, _, hValue, hSign, hMatch, _⟩ := positiveRegularConcordance A B
    (localGalois K L σ (.inr v)) degree (r + 1)
    (isCyclicAlgebra_localGalois K L σ degree (.inr v) hCyclic)
    baseHaar upperHaar gammaLocal hReg hNorm Set.univ Filter.univ_mem
  exact ⟨upperTest, f, hMatch, hSign, hValue⟩

/-- Enlarge any designated finite set so the rational pair is integral and unit
concordance holds outside it. At the additional places the retained factors can
be chosen with nonnegative ordinary values and value one at the rational norm. -/
def RationalFinitePlaceTestsStatement : Prop :=
  have := ‹NumberField L›;
  ∀ (σ : L ≃ₐ[K] L) (degree r : ℕ), IsCyclicAlgebra σ degree →
    ∀ (delta : Langlands.GeneralLinear (r + 1) L) (gamma : Langlands.GeneralLinear (r + 1) K),
    IsNormAssociated σ degree delta gamma → IsRegularSemisimple gamma →
    ∀ (s₀ : Finset (FinitePlace K)),
    let qG := rational K G₀ ((GeneralLinearGroupPoints.rationalEquiv K (r + 1)).symm gamma)
    let qW := rational K W ((rationalWeilGLEquiv K L (r + 1)).symm delta)
    ∃ s : Finset (FinitePlace K), s₀ ⊆ s ∧
      (∀ v ∉ s,
        atPlace K G₀ (.inr v) qG ∈ glIntegralFamily K (r + 1) (.inr v) ∧
        atPlace K W (.inr v) qW ∈ localIntegralFamily K L (r + 1) (.inr v) ∧
        ∀ (baseHaar : Measure GLA) (upperHaar : Measure GLB) [baseHaar.IsHaarMeasure] [upperHaar.IsHaarMeasure],
          let U := Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1))
            (v.adicCompletionIntegers K).toSubring
          let V := Langlands.GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (localIntegers K L v)
          baseHaar U = 1 → upperHaar V = 1 →
          AreConcordant (F := A) (localGalois K L σ (.inr v)) degree baseHaar upperHaar
            ((V : Set GLB).indicator 1) ((U : Set GLA).indicator 1)) ∧
      ∀ v ∈ s, v ∉ s₀ → ∀ (baseHaar : Measure GLA) (upperHaar : Measure GLB) [baseHaar.IsHaarMeasure] [upperHaar.IsHaarMeasure],
        ∃ (upperTest : SchwartzBruhat GLB) (f : SchwartzBruhat GLA),
          AreConcordant (F := A) (localGalois K L σ (.inr v)) degree baseHaar upperHaar upperTest f ∧
          (∀ x, 0 ≤ f x) ∧ f (Matrix.GeneralLinearGroup.map (algebraMap K A) gamma) = 1

theorem rationalFinitePlaceTests : RationalFinitePlaceTestsStatement K L := by
  classical
  intro σ degree r hCyclic delta gamma hAssoc hRegular s₀ qG qW
  have hIntegralG := eventually_glIntegralFamily K (r + 1) qG
  have hIntegralW := eventually_weilIntegralFamily K L (r + 1) qW
  have hUnit := cofiniteUnitConcordance K L σ degree r hCyclic
  have h := hIntegralG.and (hIntegralW.and hUnit)
  let bad := Filter.eventually_cofinite.mp h
  let exceptions := bad.toFinset
  refine ⟨s₀ ∪ exceptions, Finset.subset_union_left, fun v hv => ?_, ?_⟩
  · by_contra hNot
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset bad).mpr hNot))
  · intro v _ _ baseHaar upperHaar _ _
    exact positiveConcordance_atRationalNorm K L σ degree r hCyclic delta gamma hAssoc hRegular v baseHaar upperHaar

end Langlands.TraceFormula
