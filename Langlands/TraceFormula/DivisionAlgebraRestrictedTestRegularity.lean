import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularityStatement
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology

/-!
# Regularity of restricted product tests on the units of a finite-dimensional algebra

This module proves `DivisionAlgebraRestrictedTestRegularityStatement`: on the adelic points of
the unit group of a finite-dimensional algebra `A` over a number field `E`, the restricted
product of a smooth compactly supported kernel on `GL_n(E_∞)` read through a matrix chart of
`E_∞ ⊗ A`, of locally constant compactly supported functions at finitely many finite places and
of the indicator functions of a uniformly integral family of compact open subgroups at the
other finite places is an adelic test function.

The proof applies `AdelicGroupPoints.isAdelicTestFunction_restrictedProduct` to the unit group.
The archimedean factor is continuous and compactly supported because the matrix chart of the
archimedean points is a homeomorphism (`FiniteAlgebraUnits.pointChartHomeomorph`), and it is
plot-smooth because the matrix entries of the chart are linear combinations, with constant
coefficients, of the values of regular functions (`infiniteChart_entry`).
See `DivisionAlgebraRestrictedTestRegularity.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped Classical CategoryTheory.MonObj TensorProduct Manifold ContDiff
  Matrix.Norms.Operator
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

set_option autoImplicit false

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false

namespace DivisionAlgebraRestrictedTestRegularity

/-- Matrices over a topological ring carry the module topology. -/
private local instance matrixModuleTopology (B : Type) [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] (n : ℕ) : IsModuleTopology B (Matrix (Fin n) (Fin n) B) :=
  inferInstanceAs (IsModuleTopology B (Fin n → Fin n → B))

private local instance infiniteAdeleT2 (E : Type) [Field E] : T2Space (InfiniteAdeleRing E) :=
  inferInstanceAs (T2Space ((v : NumberField.InfinitePlace E) → v.Completion))

private local instance infiniteAdeleSecondCountable (E : Type) [Field E] [NumberField E] :
    SecondCountableTopology (InfiniteAdeleRing E) :=
  infiniteAdeles_secondCountableTopology E

/-- A matrix-valued map is smooth as soon as its entries are. -/
private theorem contMDiff_matrix_of_entries {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type} [TopologicalSpace M] [ChartedSpace V M] {n : ℕ}
    {f : M → Matrix (Fin n) (Fin n) B}
    (hf : ∀ i j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, B) ∞ (fun x => f x i j)) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Matrix (Fin n) (Fin n) B) ∞ f := by
  let assemble : (Fin n → Fin n → B) →L[ℝ] Matrix (Fin n) (Fin n) B :=
    { toLinearMap := LinearMap.id
      cont := continuous_id }
  have h : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → Fin n → B) ∞ (fun x => fun i j => f x i j) :=
    contMDiff_pi_module_iff.mpr (fun i => contMDiff_pi_module_iff.mpr (hf i))
  exact assemble.contDiff.contMDiff.comp h

variable (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] (n : ℕ)
  (sInf : InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
    Matrix (Fin n) (Fin n) (InfiniteAdeleRing E))

set_option hygiene false in
/-- The unit group scheme of `A`, for the bound variables `E` and `A`. -/
local notation "Gₐ" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)

/-- The matrix chart of the archimedean points of the unit group of `A` attached to an
isomorphism `sInf` of `E_∞ ⊗ A` with a matrix algebra. -/
def infiniteChart (x : InfiniteAdelicGroupPoints E Gₐ) :
    Matrix.GeneralLinearGroup (Fin n) (InfiniteAdeleRing E) :=
  Units.mapEquiv sInf.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv E A x)

omit [NumberField E] in
/-- The entries of the matrix chart are linear combinations, with constant coefficients, of
the values of the coordinate functions. -/
theorem infiniteChart_entry (x : InfiniteAdelicGroupPoints E Gₐ) (i j : Fin n) :
    (infiniteChart E A n sInf x).1 i j =
      ∑ k, (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)).affinePointEvaluation
          (CommAlgCat.of E (InfiniteAdeleRing E)) x
          (FiniteAlgebraUnits.coordinateFunction (Module.finBasis E A) k) *
        sInf ((Module.finBasis E A).baseChange (InfiniteAdeleRing E) k) i j := by
  have hval : (infiniteChart E A n sInf x).1 =
      sInf (finiteAlgebraInfiniteUnitEquiv E A x : InfiniteAdeleRing E ⊗[E] A) := rfl
  rw [hval]
  conv_lhs => rw [← ((Module.finBasis E A).baseChange (InfiniteAdeleRing E)).sum_repr
    (finiteAlgebraInfiniteUnitEquiv E A x : InfiniteAdeleRing E ⊗[E] A)]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ∀ (c : InfiniteAdeleRing E) (y : InfiniteAdeleRing E ⊗[E] A),
      sInf (c • y) = c • sInf y from fun c y => sInf.toLinearEquiv.map_smul c y,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact FiniteAlgebraUnits.repr_affinePointsEquiv (Module.finBasis E A) (InfiniteAdeleRing E) x k

omit [NumberField E] in
/-- The matrix chart is continuous. -/
theorem continuous_infiniteChart : Continuous (infiniteChart E A n sInf) :=
  FiniteAlgebraUnits.continuous_pointChart (Module.finBasis E A) (InfiniteAdeleRing E) sInf

/-- A compactly supported function on `GL_n(E_∞)` read through the matrix chart has compact
support. -/
theorem hasCompactSupport_comp_infiniteChart
    {f : Matrix.GeneralLinearGroup (Fin n) (InfiniteAdeleRing E) → ℂ}
    (hf : HasCompactSupport f) :
    HasCompactSupport fun x : InfiniteAdelicGroupPoints E Gₐ => f (infiniteChart E A n sInf x) :=
  hf.comp_homeomorph (FiniteAlgebraUnits.pointChartHomeomorph (Module.finBasis E A)
    (InfiniteAdeleRing E) sInf).toHomeomorph

/-- A smooth function on `GL_n(E_∞)` read through the matrix chart is plot-smooth. -/
theorem comp_infiniteChart_mem_plotSmooth (f : ArchimedeanGL.SmoothFunctions E n) :
    (fun x : InfiniteAdelicGroupPoints E Gₐ => f.1 (infiniteChart E A n sInf x)) ∈
      InfinitePlotSmoothFunctions E Gₐ := by
  intro V _ _ M _ _ p hp
  have hq : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ArchimedeanMatrix E n) ∞
      (fun x => archimedeanGLCoordinates E n (infiniteChart E A n sInf (p x))) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    apply contMDiff_matrix_of_entries
    intro i j
    have hentry : (fun x => (Units.val ∘ fun x =>
        archimedeanGLCoordinates E n (infiniteChart E A n sInf (p x))) x i j) = fun x =>
        ∑ k, (InfiniteAdeleRing.ringEquiv_mixedSpace E).toRingHom
            ((FiniteAlgebraUnits.groupScheme (Module.finBasis E A)).affinePointEvaluation
              (CommAlgCat.of E (InfiniteAdeleRing E)) (p x)
              (FiniteAlgebraUnits.coordinateFunction (Module.finBasis E A) k)) *
          (InfiniteAdeleRing.ringEquiv_mixedSpace E).toRingHom
            (sInf ((Module.finBasis E A).baseChange (InfiniteAdeleRing E) k) i j) := by
      funext x
      change (InfiniteAdeleRing.ringEquiv_mixedSpace E).toRingHom
        ((infiniteChart E A n sInf (p x)).1 i j) = _
      rw [infiniteChart_entry, map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
    rw [hentry]
    exact contMDiff_finsetSum fun k _ =>
      (contDiff_mul (𝕜 := ℝ) (𝔸 := mixedEmbedding.mixedSpace E)).contMDiff.comp
        ((hp (FiniteAlgebraUnits.coordinateFunction (Module.finBasis E A) k)).prodMk_space
          contMDiff_const)
  have h := f.property.comp hq
  simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using h

end DivisionAlgebraRestrictedTestRegularity

open DivisionAlgebraRestrictedTestRegularity in
/-- Restricted product tests on the adelic points of the unit group of a finite-dimensional
algebra over a number field are adelic test functions. -/
theorem divisionAlgebraRestrictedTestRegularity :
    DivisionAlgebraRestrictedTestRegularityStatement := by
  intro E _ _ A _ _ _ n sInf U' hint hae hoc S fInf φ' hφ' f' hf'
  have hfun : f' = _ := funext hf'
  rw [hfun]
  exact isAdelicTestFunction_restrictedProduct E
    (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) U' hint hae
    (fun p => (hoc p).1) (fun p => (hoc p).2) S _
    ((ArchimedeanGL.continuous E n fInf.1).comp (continuous_infiniteChart E A n sInf))
    (hasCompactSupport_comp_infiniteChart E A n sInf fInf.property)
    (comp_infiniteChart_mem_plotSmooth E A n sInf fInf.1) φ' hφ'

end Langlands.TraceFormula
