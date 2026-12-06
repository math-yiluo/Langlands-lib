module

public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleH1Vanishing.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
public import StacksFrontier.AlgebraicGeometry.CoherentKernel.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequence
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.TwoOutOfThree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Degree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.Algebra.Homology.StrictlyPerfectRestriction
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Linear series on a proper curve

A *linear series* of degree `d` and dimension `r`, classically a `𝔤^r_d`, on a proper scheme of
dimension at most one over a field `k` is an invertible sheaf of degree `d` together with an
`(r + 1)`-dimensional subspace of its space of global sections. Passing to a subspace of a linear
series produces a linear series of the same degree and any smaller dimension.

## Main definitions

* `AlgebraicGeometry.LinearSeries`: a linear series on a proper curve.
* `AlgebraicGeometry.tensorPowSucc`: the tensor powers `ℒ^{⊗ n}` of a module on a scheme.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_unit_zero_eq_one`: on a scheme over `k` whose only
  global functions are the constants, `dim_k H⁰(X, 𝒪_X) = 1`.
* `AlgebraicGeometry.linearSeries_nonempty_of_le`: a linear series of dimension `r` yields one of
  the same degree and every dimension at most `r`.
* `AlgebraicGeometry.linearSeries_dimension_le_degree`: on a proper curve whose only global regular
  functions are the constants, a `𝔤^r_d` has `r ≤ d`.
* `AlgebraicGeometry.genus_eq_zero_of_linearSeries_dimension_eq_degree`: such a curve carrying a
  `𝔤^d_d` of positive degree `d` has genus zero.
* `AlgebraicGeometry.linearSeries_dimension_le_degree_and_genus_eq_zero`: both of these statements
  together.
* `AlgebraicGeometry.nonempty_linearSeries_zero_zero`: such a curve carries a `𝔤^0_0`.
* `AlgebraicGeometry.exists_counterexample_to_displayed_statement_of_tag_0CCS_at_zero`: such a
  curve of nonzero genus carries a `𝔤^r_d` with `r = d`.
* `AlgebraicGeometry.tensorPowSuccIsoTensorPowModule`: the tensor powers above agree with
  `Stacks.Ample.tensorPowModule` in nonnegative degree.
* `AlgebraicGeometry.exists_isZero_cohomologyOverField_one_tensorPowSucc_of_isAmple`: an ample
  invertible module on a scheme proper over a field has a tensor power with vanishing `H¹`.

## References

* [Stacks Project, Tag 0CCN](https://stacks.math.columbia.edu/tag/0CCN)
* [Stacks Project, Tag 0CCQ](https://stacks.math.columbia.edu/tag/0CCQ)
* [Stacks Project, Tag 0CCS](https://stacks.math.columbia.edu/tag/0CCS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-! ### Degree-zero cohomology as global sections -/

/-- Degree-zero cohomology over the base field is the module of global sections, with scalars
restricted along the structure morphism. -/
private def cohomologyOverFieldZeroIsoEvaluation (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    cohomologyOverField k f F 0 ≅
      (ModuleCat.restrictScalars
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj F) :=
  (ModuleCat.restrictScalars _).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf
      (Opposite.op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)

/-- On a scheme over a field whose only global functions are the constants, the degree-zero
cohomology of the structure sheaf is one-dimensional. -/
public theorem finrank_cohomologyOverField_unit_zero_eq_one {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) = 1 := by
  have happ : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
    rw [show f.appLE ⊤ ⊤ (by simp) = f.appTop from by
      simpa [Scheme.Hom.appTop] using f.appLE_eq_app (U := ⊤)]
  have hρ :
      Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom := by
    rw [happ]
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  set ρ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  let φ : k →ₗ[k] (ModuleCat.restrictScalars ρ).obj
      ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
    { toFun := fun a => ρ a
      map_add' := fun a b => map_add ρ a b
      map_smul' := fun a b => map_mul ρ a b }
  rw [(cohomologyOverFieldZeroIsoEvaluation k f
      (SheafOfModules.unit X.ringCatSheaf)).toLinearEquiv.finrank_eq,
    ← (LinearEquiv.ofBijective φ hρ).finrank_eq, Module.finrank_self]

/-! ### Two pieces of linear algebra about exact sequences -/

/-! ### The exact sequence of a nonzero section of a linear series -/

/-! ### The dimension of the space of sections of a linear series -/

/-! ### Stacks Tag 0CCS -/

/-! ### Tensor powers and the twisted sequence of a regular section -/

section Twist

open MonoidalCategory Opposite CategoryTheory.Limits

attribute [local instance] schemeModulesMonoidal

/-! ### The tensor powers of the ampleness theory -/

/-! ### Ampleness of the sheaf of the series -/

/-! ### The source's statement at `r = d = 0` -/

/-! ### Stacks Tag 0CCS, whole -/

end Twist

end AlgebraicGeometry

end
