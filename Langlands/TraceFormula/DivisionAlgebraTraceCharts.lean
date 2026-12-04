import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement
import Langlands.TraceFormula.RestrictedArchimedeanTrace
import Langlands.TraceFormula.RestrictedSphericalHecke
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart

/-! # Local and archimedean charts for the division-algebra trace comparison -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.HarmonicAnalysis Langlands.Hecke

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
  {p : Langlands.Global.FinitePlace F}

local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local notation "MatrixGL" => FiniteLocalGL F (r + 1) p
local notation "MatUnits" => Langlands.GeneralLinear (r + 1) (FiniteCompletion F p)
local notation "K₀" => Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r
local notation "hK₀" => Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r
local notation "ν₀" => Unramified.sphericalHaar (CompletionPadic.padicField p) r
local notation "H₀" => Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r

namespace SphericalTraceChart

/-- The canonical spherical chart of the local points of `GL_{r+1}`. -/
def ofGeneralLinear (F : Type) [Field F] [NumberField F] (r : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    SphericalTraceChart p r (localHaar F r p) (integralOpenSubgroup F r p) :=
  ⟨localChart F r p, measurePreserving_localChart F r p, mem_glIntegralSubgroup_iff F r p⟩

open FiniteAlgebraUnits.PlaceChart in
/-- The spherical chart of a split local algebra, for a subgroup specified by its comap. -/
def ofSplit (A : Type) [Ring A] [Algebra F A] [FiniteDimensional F A]
    (s : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
    (U : OpenSubgroup (PlaceGroupPoints F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (.inr p)))
    (hU : U.toSubgroup = (FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r s).toSubgroup) :
    SphericalTraceChart p r (FiniteAlgebraUnits.PlaceChart.localHaar A p r s) U where
  chart := splitChart A p r s
  measurePreserving := measurePreserving_splitChart A p r s
  mem_iff g := by
    change g ∈ U.toSubgroup ↔ _
    rw [hU]
    exact mem_integralOpenSubgroup_iff A p r s g

end SphericalTraceChart

section SphericalTests

private abbrev completionMatrixTopology : TopologicalSpace MatUnits :=
  inferInstanceAs (TopologicalSpace MatrixGL)

local instance sphericalTopology : TopologicalSpace MatrixGL := canonicalTopology F r p
local instance sphericalTopologicalGroup : IsTopologicalGroup MatrixGL :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance sphericalMeasurable : MeasurableSpace MatrixGL := borel _
local instance sphericalBorel : BorelSpace MatrixGL := ⟨rfl⟩
local instance sphericalHaar_isHaar : (ν₀).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

/-- A spherical Hecke function viewed as a Schwartz–Bruhat test in the
matrix-units topology used for locally matching functions. -/
def sphericalMatrixTest (a : H₀) :
    @SchwartzBruhat MatUnits (completionMatrixTopology (F := F) (r := r) (p := p)) := by
  let f : MatUnits → ℂ := fun x => a x
  have hf : f ∈ @schwartzBruhatSubmodule MatUnits (canonicalTopology F r p) :=
    (Character.cornerTest ν₀ K₀ hK₀ a).property
  exact ⟨f, (congrArg (fun t : TopologicalSpace MatUnits =>
    f ∈ @schwartzBruhatSubmodule MatUnits t) (FiniteAdelicGL.localGL_topology_eq F p (r + 1))).mpr hf⟩

@[simp]
theorem sphericalMatrixTest_apply (a : H₀) (x : MatUnits) :
    sphericalMatrixTest a x = a x := rfl

end SphericalTests

/-- The matrix test pulls back to the same Hecke function through the affine-points chart
and through the spherical chart of the general linear group. -/
theorem pullback_sphericalMatrixTest_generalLinear (a : H₀) :
    TestFunction.pullback (localGLHomeomorph F (r + 1) (.inr p)).toHomeomorph
      (sphericalMatrixTest a) =
    Character.cornerTest _ _ (isCompact_integralOpenSubgroup F r p)
      ((SphericalTraceChart.ofGeneralLinear F r p).pullback
        (isCompact_integralOpenSubgroup F r p) a) := by
  apply Langlands.Hecke.TestFunction.ext
  intro x
  let y : MatUnits := localGLHomeomorph F (r + 1) (.inr p) x
  change sphericalMatrixTest a y =
    (SphericalTraceChart.ofGeneralLinear F r p).pullback
      (isCompact_integralOpenSubgroup F r p) a x
  rw [sphericalMatrixTest_apply, SphericalTraceChart.pullback_apply]
  apply congrArg (fun y : MatUnits => a y)
  change localGLHomeomorph F (r + 1) (.inr p) x = localChart F r p x
  rw [localChart_apply]
  exact GroupScheme.GeneralLinear.affinePointsHomeomorph_apply (Fin (r + 1))
    (CommRingCat.of F) (placeCompletion F (.inr p)) x

open FiniteAlgebraUnits.PlaceChart in
/-- At a split place, the matrix test pulls back to the local Hecke corner
when the compact open subgroup is the inverse image of the spherical one. -/
theorem pullback_sphericalMatrixTest_split (A : Type) [Ring A] [Algebra F A]
    [FiniteDimensional F A]
    (s : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
    (U : OpenSubgroup (PlaceGroupPoints F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (.inr p)))
    (hU : U.toSubgroup = (FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r s).toSubgroup)
    (hc : IsCompact (U : Set (PlaceGroupPoints F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (.inr p)))) (a : H₀) :
    TestFunction.pullback (matrixChart A p r s).toHomeomorph (sphericalMatrixTest a) =
    Character.cornerTest _ _ hc ((SphericalTraceChart.ofSplit A s U hU).pullback hc a) := by
  apply Langlands.Hecke.TestFunction.ext
  intro x
  rw [TestFunction.pullback_apply, sphericalMatrixTest_apply]
  change _ = (SphericalTraceChart.ofSplit A s U hU).pullback hc a x
  rw [SphericalTraceChart.pullback_apply]
  apply congrArg (fun y : MatUnits => a y)
  change matrixChart A p r s x = splitChart A p r s x
  rfl

section Infinite

variable (A : Type) [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- The archimedean points of the unit group of `A` in a split matrix chart. -/
def finiteAlgebraInfiniteChart
    (s : InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F)) :
    InfiniteAdelicGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) ≃ₜ*
      InfiniteAdelicGL F (r + 1) := by
  letI : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space ((v : NumberField.InfinitePlace F) → v.Completion))
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    infiniteAdeles_secondCountableTopology F
  letI : LocallyCompactSpace (InfiniteAdeleRing F) :=
    inferInstanceAs (LocallyCompactSpace ((v : NumberField.InfinitePlace F) → v.Completion))
  letI : IsModuleTopology (InfiniteAdeleRing F)
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F)) :=
    inferInstanceAs (IsModuleTopology (InfiniteAdeleRing F)
      (Fin (r + 1) → Fin (r + 1) → InfiniteAdeleRing F))
  exact FiniteAlgebraUnits.pointChartHomeomorph (Module.finBasis F A) (InfiniteAdeleRing F) s

@[simp]
theorem finiteAlgebraInfiniteChart_apply
    (s : InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F))
    (x : InfiniteAdelicGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))) :
    finiteAlgebraInfiniteChart A s x =
      Units.mapEquiv s.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv F A x) := rfl

end Infinite

end Langlands.TraceFormula
