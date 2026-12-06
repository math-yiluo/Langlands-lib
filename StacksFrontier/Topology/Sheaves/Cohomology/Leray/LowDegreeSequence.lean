module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import StacksFrontier.Homology.Injectives.Sheaf.AbelianSheavesOnSpace
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.Equivalence
public import StacksFrontier.Algebra.Homology.RightDerivedEdge
public import StacksFrontier.Topology.Sheaves.Cohomology.Leray.AbelianSheafSpectralSequence
public import Mathlib.Algebra.Category.Grp.EpiMono
public import StacksFrontier.Algebra.Homology.RightDerivedCoEdge
public import StacksFrontier.Algebra.Homology.DerivedFunctorLongExact
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.AbelianCohomologySheafOnSections
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The low-degree Leray sequence for abelian sheaves

For a continuous map `f : X ⟶ Y` and an abelian sheaf `F` on `X` the Leray spectral sequence has
a five-term exact sequence in low degrees; its first nontrivial piece is

  `0 ⟶ H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)`.

This file sets up the abelian-sheaf side of [Stacks, Tag 01F2]: the cohomology functors
`Hⁿ(U, -)` on abelian sheaves in a coefficient universe that may be larger than the universe of
the space, the structure `AbelianLerayLowDegreeData` recording the two edge maps together with
their characterisations and the exactness between them, and the construction of the first edge
map `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)`.

The first edge map is the instance `P := f_*`, `Q := Γ(Y, -)` of the general edge morphism
`Stacks.Cohomology.RightDerivedEdge.edge`, which is possible because `Γ(Y, -) ∘ f_*` is
*literally* `Γ(X, -)`: taking global sections of `f_* F` means evaluating `F` on
`(Opens.map f).obj ⊤`, which is `⊤` by `TopologicalSpace.Opens.map_top`, and that is a
definitional equality (`abelianPushforward_comp_abelianSections`).  The only input the
construction needs beyond the general edge morphism is that `f_*` preserves injective objects.

## Main definitions

* `Stacks.Cohomology.LerayLowDegree.abelianSections`, `abelianPushforward`,
  `abelianCohomology`, `abelianCohomologyRestriction`, `abelianSectionsCycles`: the abelian-sheaf
  vocabulary, at a coefficient universe containing that of the space.
* `Stacks.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData`: the low-degree Leray data.
* `Stacks.Cohomology.LerayLowDegree.abelianEdgeMap`: the first edge map
  `Hⁿ(Y, f_* -) ⟶ Hⁿ(X, -)`, i.e. the `edgeMap` field of `AbelianLerayLowDegreeData`.

## Main results

* `Stacks.Cohomology.LerayLowDegree.abelianPushforward_comp_abelianSections`: global sections on
  `X` *are* global sections on `Y` of the direct image.
* `Stacks.Cohomology.LerayLowDegree.abelianEdgeMap_eq`: any augmentation-preserving comparison of
  injective resolutions computes the first edge map, i.e. the `edgeMap_eq` field.
* `Stacks.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData.mem_range_edgeMap_iff`: the image of
  the injective first edge map consists exactly of the classes that vanish over the inverse
  images of neighbourhoods of every point of `Y`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 01DG](https://stacks.math.columbia.edu/tag/01DG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace Stacks.Cohomology.LerayLowDegree

/-- Abelian sheaves in any universe containing that of the space admit sheafification. -/
theorem abelianSheafHasSheafify (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u v} := by
  let : PreservesLimits (forget AddCommGrpCat.{max u v}) :=
    AddCommGrpCat.forget_preservesLimits
  let : ∀ U : Opens X, Small.{u} ((Opens.grothendieckTopology X).Cover U)ᵒᵖ :=
    fun U ↦ inferInstance
  exact hasSheafifyEssentiallySmallSite (Opens.grothendieckTopology X) AddCommGrpCat

attribute [local instance] abelianSheafHasSheafify

/-- **Abelian sheaves have enough injectives** ([Stacks, Tag 01DG]), in any coefficient universe
containing that of the space.  The site `Opens X` is `u`-small, hence essentially small in the
larger universe, and `AddCommGrpCat` is a Grothendieck abelian category there, so the sheaf
category is Grothendieck abelian and therefore has enough injectives. -/
@[stacks 01DG "enough injectives"]
instance abelianSheafEnoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :=
  Stacks.Injectives.abelianSheaf_enoughInjectives.{u, v} X

/-- Sections of an abelian sheaf on an open subset. -/
abbrev abelianSections (X : TopCat.{u}) (U : Opens X) :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{v}).obj (op U)

/-- Taking sections is additive. -/
instance abelianSections_additive (X : TopCat.{u}) (U : Opens X) :
    (abelianSections.{u, v} X U).Additive := by
  change (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive
  infer_instance

/-- The ordinary direct image of abelian sheaves. -/
abbrev abelianPushforward {X Y : TopCat.{u}} (f : X ⟶ Y) :=
  (Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{v}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- Direct image of abelian sheaves is additive. -/
instance abelianPushforward_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (abelianPushforward.{u, v} f).Additive where
  map_add := by intros; rfl

/-- Abelian-sheaf cohomology on an open subset, computed by injective resolutions. -/
abbrev abelianCohomology (X : TopCat.{u}) (U : Opens X) (n : ℕ) :=
  (abelianSections.{u, max u v} X U).rightDerived n

section EdgeMap

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

variable [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

/-- **The first Leray edge map** `Hⁿ(Y, f_* F) ⟶ Hⁿ(X, F)` for abelian sheaves, natural in `F`:
the `edgeMap` field of `AbelianLerayLowDegreeData`.  It is the edge morphism of the composite
`Γ(Y, -) ∘ f_* = Γ(X, -)` of right derived functors, which requires no exactness hypothesis on
`f_*`, only that `f_*` preserves injective objects. -/
def abelianEdgeMap (n : ℕ) :
    abelianPushforward.{u, max u v} f ⋙ abelianCohomology.{u, v} Y ⊤ n ⟶
      abelianCohomology.{u, v} X ⊤ n :=
  RightDerivedEdge.edge (abelianPushforward.{u, max u v} f)
    (abelianSections.{u, max u v} Y ⊤) n

end EdgeMap

/-- **The direct image of abelian sheaves preserves injective objects** when the coefficient
universe is that of the space, which is the case the construction of the Leray edge map needs as
an input.  This is `Stacks.Cohomology.Leray.pushforward_preservesInjectiveObjects`; it is
recorded here in the `abelianPushforward` spelling. -/
instance abelianPushforward_preservesInjectiveObjects {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (abelianPushforward.{u, u} f).PreservesInjectiveObjects :=
  Leray.pushforward_preservesInjectiveObjects f

end Stacks.Cohomology.LerayLowDegree

end

-- ===== merged from StacksDraft.Ch20.Sec13.Tag01F2LowDegree2 =====

/-!
# The second Leray edge map for abelian sheaves

This file instantiates the co-edge morphism of
`Stacks.Cohomology.RightDerivedCoEdge.secondEdge` at `P = f_*`, `Q = Γ(Y, -)` and so supplies the
`secondEdgeMap` and `secondEdgeMap_eq` fields of
`Stacks.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData`, the second nontrivial map

  `Hⁿ(X, F) ⟶ Γ(Y, Rⁿ f_* F)`

of the five-term exact sequence of [Stacks, Tag 01F2].  It also supplies the `edgeMap_injective`
field, by instantiating `Stacks.Cohomology.RightDerivedCoEdge.mono_edge_app_one` at the same pair
and reading a monomorphism of abelian groups as an injective map.

The only input beyond the general construction is that `Γ(Y, -)` is left exact.  That is true for a
structural reason: taking sections over an open subset is `sheafToPresheaf` followed by evaluation,
and both of those preserve limits, the first because `Sheaf` limits are computed in presheaves.
Note that, unlike the first edge map
`Stacks.Cohomology.LerayLowDegree.abelianEdgeMap`, the second one needs *no* hypothesis that `f_*`
preserve injective objects, so it is available at the full universe generality
`AddCommGrpCat.{max u v}` with no instance side condition.

The identity `Γ(Y, -) ∘ f_* = Γ(X, -)` is `rfl`
(`Stacks.Cohomology.LerayLowDegree.abelianPushforward_comp_abelianSections`), which is what makes
the source of the co-edge morphism literally `Hⁿ(X, -)`.

## Main definitions

* `Stacks.Cohomology.LerayLowDegree.abelianSecondEdgeMap`: the second edge map
  `Hⁿ(X, -) ⟶ Γ(Y, Rⁿ f_* -)`, i.e. the `secondEdgeMap` field of
  `AbelianLerayLowDegreeData`.

## Main results

* `Stacks.Cohomology.LerayLowDegree.abelianSections_preservesFiniteLimits`: taking sections of an
  abelian sheaf over an open subset is left exact.
* `Stacks.Cohomology.LerayLowDegree.abelianSecondEdgeMap_eq`: on sections of the cycles, the
  second edge map is `Γ(Y, -)` applied to the projection onto the cohomology sheaf, i.e. the
  `secondEdgeMap_eq` field of `AbelianLerayLowDegreeData`.
* `Stacks.Cohomology.LerayLowDegree.abelianEdgeMap_injective`: the first edge map
  `H¹(Y, f_* F) ⟶ H¹(X, F)` is injective, i.e. the `edgeMap_injective` field of
  `AbelianLerayLowDegreeData`.
* `Stacks.Cohomology.LerayLowDegree.abelianEdgeMap_comp_abelianSecondEdgeMap`: the two edge maps
  compose to zero, i.e. the `edgeMap_secondEdgeMap` field of `AbelianLerayLowDegreeData`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace Stacks.Cohomology.LerayLowDegree

attribute [local instance] abelianSheafHasSheafify

section SecondEdgeMap

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

end SecondEdgeMap

section BothEdgeMaps

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

/-- **The first Leray edge map `H¹(Y, f_* F) ⟶ H¹(X, F)` is injective**: the `edgeMap_injective`
field of `AbelianLerayLowDegreeData`.  This is the general monomorphy of the degree-one edge
morphism of a composite of right derived functors with a left exact inner functor; `f_*` is left
exact because it is a right adjoint. -/
theorem abelianEdgeMap_injective
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}) :
    Function.Injective ((abelianEdgeMap.{u, v} f 1).app F) :=
  (AddCommGrpCat.mono_iff_injective _).1
    (RightDerivedCoEdge.mono_edge_app_one (abelianPushforward.{u, max u v} f)
      (abelianSections.{u, max u v} Y ⊤) F)

end BothEdgeMaps

end Stacks.Cohomology.LerayLowDegree

end

-- ===== merged from StacksDraft.Ch20.Sec13.Tag01F2LowDegree3 =====

/-!
# Exactness of the low-degree Leray sequence for abelian sheaves

This file supplies the `exact` field of
`Stacks.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData`, the exactness

  `H¹(Y, f_* F) ⟶ H¹(X, F) ⟶ Γ(Y, R¹ f_* F)`

at the middle term, by instantiating
`Stacks.Cohomology.RightDerivedDeltaOne.exact_edge_secondEdge` at `P = f_*`, `Q = Γ(Y, -)`.  The
two inputs beyond the general statement are that `f_*` is left exact — it is a right adjoint — and
that `Γ(Y, -)` is left exact, which is
`Stacks.Cohomology.LerayLowDegree.abelianSections_preservesFiniteLimits`.

As with the first edge map, the only hypothesis that is not available at the full universe
generality `AddCommGrpCat.{max u v}` is that `f_*` preserves injective objects, which is carried
as an instance argument.

## Main results

* `Stacks.Cohomology.LerayLowDegree.abelianPushforward_preservesFiniteLimits`: the direct image of
  abelian sheaves is left exact.
* `Stacks.Cohomology.LerayLowDegree.abelianExact`: the `exact` field of
  `AbelianLerayLowDegreeData`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v

namespace Stacks.Cohomology.LerayLowDegree

attribute [local instance] abelianSheafHasSheafify

section Exactness

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  [(abelianPushforward.{u, max u v} f).PreservesInjectiveObjects]

end Exactness

end Stacks.Cohomology.LerayLowDegree

end

-- ===== merged from StacksDraft.Ch20.Sec13.Tag01F2LowDegree4 =====

/-!
# The local vanishing criterion of the low-degree Leray sequence for abelian sheaves

This file supplies the last field of
`Stacks.Cohomology.LerayLowDegree.AbelianLerayLowDegreeData`, the criterion

  `ξ ↦ 0 in Γ(Y, R¹ f_* F)` ⟺ `ξ|_{f⁻¹V} = 0` for some neighbourhood `V` of every point of `Y`,

and assembles the eight fields into the data itself.

Everything is read off one injective resolution `I` of `F`.  Writing `K = f_* I`, the second
edge map is, through the comparison isomorphisms, the canonical map
`H¹(Γ(Y, K)) ⟶ Γ(Y, H¹ K)` of
`Stacks.Cohomology.RightDerivedCoEdge.homologyToMapHomology`
(`Stacks.Cohomology.RightDerivedCoEdge.isoRightDerivedObjComp_inv_comp_secondEdgeApp`), and the
restriction map in cohomology is, through the same comparison on the left, the map induced on
homology by restricting sections from `Y` to `V`
(`CategoryTheory.InjectiveResolution.rightDerived_app_eq`).  Both comparison isomorphisms are
isomorphisms of abelian groups, so they may be cancelled from a vanishing statement, and what is
left is exactly
`Stacks.Cohomology.AbelianHigherDirectImage.homologyToMapHomology_eq_zero_iff`.

The identification of the two restriction maps is definitional: taking sections of `f_* G` over
`V` *is* taking sections of `G` over `f⁻¹V`, and the two inclusions `f⁻¹V ⟶ f⁻¹⊤ = ⊤` involved
are the same morphism of `Opens X`.

As with the second edge map itself, no hypothesis that `f_*` preserve injective objects is
needed for the criterion; it is needed only to have the first edge map, so the assembled data
carries it as an instance argument.

## Main definitions

* `Stacks.Cohomology.LerayLowDegree.abelianLerayLowDegreeData`: the low-degree Leray data for
  abelian sheaves, with all eight fields supplied.

## Main results

* `Stacks.Cohomology.LerayLowDegree.abelianSecondEdgeMap_app_eq_zero_iff`: the
  `secondEdgeMap_eq_zero_iff` field of `AbelianLerayLowDegreeData`.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 01E4](https://stacks.math.columbia.edu/tag/01E4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.RightDerivedCoEdge Stacks.Cohomology.AbelianHigherDirectImage

universe u v

namespace Stacks.Cohomology.LerayLowDegree

attribute [local instance] abelianSheafHasSheafify

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

end Stacks.Cohomology.LerayLowDegree

end
