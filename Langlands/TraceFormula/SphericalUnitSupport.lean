import Langlands.TraceFormula.LocalUnramifiedSphericalTests
import Langlands.TraceFormula.UnramifiedUnitConcordanceLevel

/-! # Support of the unit of the spherical Hecke algebra as a finite local test -/

noncomputable section

universe u

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified
open Langlands.Global Langlands.Global.AdelicFunctoriality

namespace Langlands.TraceFormula

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- The unit of the spherical Hecke algebra, read as a finite local test, vanishes outside the
integral subgroup `GL_{r+1}(O_v)`. -/
theorem mem_localIntegral_of_finiteSphericalTest_one_ne_zero {K : Type u} [Field K]
    [NumberField K] (v : Langlands.Global.FinitePlace K) (r : ℕ)
    (g : FiniteLocalGL K (r + 1) v) (hg : finiteSphericalTest v r 1 g ≠ 0) :
    g ∈ FiniteAdelicGL.localIntegral K (r + 1) v := by
  let F := CompletionPadic.padicField v
  let : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
  let := heckeFieldValuativeRel F
  let := heckeFieldLocalField F
  have hJ : (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) =
      (sphericalOpenSubgroup F r : Set (GeneralLinear (r + 1) F.Carrier)) :=
    congrArg (fun H : Subgroup (FiniteLocalGL K (r + 1) v) => (H : Set (FiniteLocalGL K (r + 1) v)))
      (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r)
  have hUnit : ⇑(1 : SphericalHeckeAlgebra F r) =
      Set.indicator (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) 1 := by
    funext x
    rw [hJ, ← standardHeckeElement_zero F r, standardHeckeElement_apply,
      standardDiagonal_zero, Hecke.TestFunction.doubleCosetSet_one]
    rfl
  have h1 : finiteSphericalTest v r 1 g = Set.indicator
      (FiniteAdelicGL.localIntegral K (r + 1) v : Set (FiniteLocalGL K (r + 1) v)) 1 g :=
    congrFun hUnit g
  by_contra h
  exact hg (h1.trans (Set.indicator_of_notMem h _))

end Langlands.TraceFormula
