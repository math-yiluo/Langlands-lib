module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.CategoryTheory.Triangulated.Quotient
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExistsKInjectiveResolution
public import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
public import StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverShortExact
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The unbounded Mayer--Vietoris triangle for a cover by two opens

Let `X` be a topological space, `O` a sheaf of rings on `X`, and `X = U ∪ V` a cover by two
opens.  This file produces, functorially in an object of the unbounded derived category
`D(O)`, the distinguished triangle

`E ⟶ Rj_{U,*}E|_U ⊕ Rj_{V,*}E|_V ⟶ Rj_{U∩V,*}E|_{U∩V} ⟶ E[1]`.

## Main definitions

* `Stacks.Cohomology.RestrictionCover.homotopyToDerived`: the functor on homotopy categories
  whose right derived functor is `Rj_{U,*}(-)|_U`.
* `Stacks.Cohomology.RestrictionCover.homotopyRestriction`: the canonical restriction map
  before deriving.
* `Stacks.Cohomology.RestrictionCover.resolutionDerivedIso`: a chosen right derived functor,
  evaluated on a complex, is computed by the functorial K-injective resolution.
* `Stacks.Cohomology.RestrictionCover.derivedCoverMiddle`: the pointwise biproduct of two
  endofunctors of the derived category, the middle term of the triangle.

## Main results

* `Stacks.Cohomology.RestrictionCover.derivedTriangleOfShortExactOnInjectives`: the connecting
  map and the distinguished triangle, for any short exact sequence of additive endofunctors of
  `Mod(O)` which is short exact at every injective object.

The Mayer--Vietoris theorem itself is **not** in this file yet; see the section "What remains"
below for the one missing ingredient and the measurement that identifies it.

## Implementation notes

The sheaf-level input is
`StacksFrontier.Topology.Sheaves.Cohomology.MayerVietoris.RestrictionCoverShortExact`:
the Mayer--Vietoris short complex of endofunctors of `Mod(O)` is short exact at every
*injective* sheaf of modules.
Since `restrictPush` is only left exact, this is the exactness that is available, and it is
exactly the hypothesis the K-injective route consumes: a K-injective resolution chosen
functorially (Tag 079P) has injective terms, so applying the three functors to it degreewise
gives a short exact sequence of cochain complexes, hence a distinguished triangle in `D(O)`,
which is then transported to the chosen right derived functors.

Rather than fixing models for the derived functors, the statement quantifies over arbitrary
functors equipped with their `IsRightDerivedFunctor` data, and characterizes the maps of the
triangle by their composites with the supplied comparison maps.

Three elaboration points are worth recording because the obvious spellings
fail.

* `IsRightDerivedFunctor`'s localization functor `L` is implicit and recovered from the unit
  `α : F ⟶ L ⋙ RF`.  With `RF` the identity functor and `α = 𝟙 Qh` the constraint
  `L ⋙ 𝟭 =?= Qh` needs structure eta, so the instance argument `[L.IsLocalization W]` is
  searched while `L` is still a metavariable and the search fails.  Writing
  `(L := DerivedCategory.Qh)` out fixes it.
* `IsGrothendieckAbelian (SheafOfModules O)` must be in scope — not merely derivable — before
  the `DerivedCategory.Qh.IsLocalization` instance can be found at all: without the
  `GrothendieckAbelian` import the search does not fail fast but runs out of heartbeats inside
  `isDefEq`.
* `DerivedCategory.Q.obj K` and `DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)`
  are only *definitionally* equal, so composites that mix them are not type-correct at
  `instances` transparency and `rw`/`simp` cannot act on them.  Every such square below is
  therefore closed in term mode, by `calc` steps that are `Category.assoc`, `congrArg`, or a
  named naturality hypothesis.  This is the same technique, and for the same reason, as in
  the `j_!` companion of Stacks Tag 08BU, in
  `StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.MayerVietorisTriangle`.

The morphism property is written out as
`HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)` at every occurrence
rather than abbreviated, so that a single spelling reaches every instance.

## References

* [Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open ExtensionByZeroModules

universe u

namespace Stacks.Cohomology.RestrictionCover

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-! ### The homotopy-category layer -/

/-! ### The identity functor as a right derived functor -/

/-! ### Descending maps into a chosen right derived functor -/

/-! ### K-injective resolutions -/

/-! ### Comparison with the functorial K-injective resolution -/

/-! ### The distinguished triangle of a sequence exact on injectives -/

/-! ### The middle term as a biproduct -/

/-- First projection out of the middle term. -/
public def restrictionCoverFst (U V : Opens X) :
    restrictionCoverMiddle O U V ⟶ restrictPush O U where
  app _ := biprod.fst
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- Second projection out of the middle term. -/
public def restrictionCoverSnd (U V : Opens X) :
    restrictionCoverMiddle O U V ⟶ restrictPush O V where
  app _ := biprod.snd
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- First inclusion into the middle term. -/
public def restrictionCoverInl (U V : Opens X) :
    restrictPush O U ⟶ restrictionCoverMiddle O U V where
  app _ := biprod.inl
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-- Second inclusion into the middle term. -/
public def restrictionCoverInr (U V : Opens X) :
    restrictPush O V ⟶ restrictionCoverMiddle O U V where
  app _ := biprod.inr
  naturality _ _ _ := by simp [restrictionCoverMiddle]

/-! ### What remains

`resolutionCoverMiddleIso`, the comparison isomorphism
`R ⋙ (restrictionCoverMiddle O U V).mapHomologicalComplex ⋙ Q ≅ Q ⋙ derivedCoverMiddle O RU RV`,
is not built here, and neither is the Mayer--Vietoris theorem that consumes it.  The component
isomorphism `coverMiddleComponentIso` above exists; what is missing is its naturality in the
complex.  The obstruction: the `HasBinaryBiproduct` instance that `biprod.hom_ext`
synthesizes for the target `(derivedCoverMiddle O RU RV).obj (Q.obj L)` is a different term from
the one carried by the `biprod.lift` in `coverMiddleComponentIso`, so in those goals
`biprod.lift_fst` does not fire at all, `rw [Iso.trans_hom]` reports that `(?α ≪≫ ?β).hom` does
not occur in a target that displays exactly that, and the defeq between the two spellings of the
comparison runs past 200000 heartbeats inside `isDefEq`.  The abstract lemmas
`biprod_lift_comp_map`, `comp_biprod_lift` and `biprod_lift_congr` above are uniform in their
instances and are the intended ingredients; what is still needed is a functor-level
identification of `Q ⋙ derivedCoverMiddle O RU RV` as the biproduct of `Q ⋙ RU` and `Q ⋙ RV`,
from which naturality follows without any pointwise `biprod` matching.
-/

end Stacks.Cohomology.RestrictionCover
