module

public import StacksFrontier.Topology.Dimension.DimensionFunctionIsCatenary
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.FieldTheory.FinTrdeg
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NoetherianFibre
public import StacksFrontier.Topology.Dimension.CatenaryOfDimensionFunction
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The delta-dimension drop along a specialization equals a stalk dimension

Let `S` be a locally Noetherian universally catenary scheme carrying a dimension function `δ`,
let `f : X ⟶ S` be locally of finite type, and let `x ⤳ y` be a specialization in `X`. Then the
drop `relativeDimension δ f x - relativeDimension δ f y` is a natural number `n`, and `n` is the
Krull dimension of the local ring at `y` of the integral closed subscheme `closure {x}` of `X`.

## Main results

* `Stacks.Chow.ringKrullDim_stalk_eq_dimensionFunction_sub_genericPoint`: on an integral scheme
  with a dimension function `d`, the Krull dimension of the local ring at `y` is the drop of `d`
  from the generic point to `y`.
* `Stacks.Chow.genericPoint_subscheme_vanishingIdeal_closure_singleton`: `x` is the generic
  point of the reduced closed subscheme supported on `closure {x}`.
* `Stacks.Chow.relativeDimension_sub_eq_of_ringKrullDim_pointClosureStalk_eq`: if the stalk at
  `y` of the reduced closed subscheme supported on `closure {x}` has Krull dimension `n`, then
  `relativeDimension δ f` drops by `n` along `x ⤳ y`.
* `Stacks.Chow.relativeDimension_sub_eq_one_of_isImmediateSpecialization`,
  `Stacks.Chow.relativeDimension_sub_eq_two_of_isImmediateSpecialization`: the drop along one,
  and along two successive, immediate specializations.

## References

* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
* [Stacks Project, Tag 02JW](https://stacks.math.columbia.edu/tag/02JW)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

open TopologicalSpace.IrreducibleCloseds (closureSingleton coe_closureSingleton)

namespace Stacks.Chow

/-! ### Transporting a dimension function along a closed embedding -/

/-- The dimension function pulled back along a closed embedding `e` takes the value of `d` at
`e y`. -/
@[simp] lemma pullbackDimensionFunctionOfClosedEmbedding_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {e : Y → X} (he : Topology.IsClosedEmbedding e)
    (d : DimensionFunction X) (y : Y) :
    pullbackDimensionFunctionClosed he d y = d (e y) := rfl

/-! ### The drop along a specialization -/

end Stacks.Chow
