module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.BaseChange
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The rank of a finite locally free sheaf and of a finite locally free morphism

Finite local freeness of a fixed rank is transported along isomorphisms, both for sheaves of
modules and for morphisms of schemes. A free sheaf on an index type of cardinality `r` has
rank `r`, the structure sheaf has rank `1`, and an isomorphism of schemes is finite locally
free of rank `1`.

On a ringed space whose structure sheaf has nonzero stalks the rank of a locally free sheaf of
modules is moreover a single locally constant function, not merely a rank at each point:
`LocallyFreeRank.locallyFreeRank` bundles the witness of [Stacks, Tag 01C9] as a `LocallyConstant`
function.

## Main definitions

* `LocallyFreeRank.locallyFreeRank`: the bundled locally constant rank function of a locally
  free sheaf of modules.
* `LocallyFreeRank.trivializationOfLocalGenerators`: the trivialisation carried by a member of
  the local-generator data of a locally free sheaf of modules.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv`: a free sheaf on an
  index type equivalent to `Fin r` is finite locally free of rank `r`.
* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit`: the structure sheaf is
  finite locally free of rank `1`.
* `Stacks.Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso`: an isomorphism of schemes is
  finite locally free of rank `1`.
* `LocallyFreeRank.isLocallyFree_on_openNeighborhoods`: the site-theoretic notion of local freeness
  of [Stacks, Tag 01C6] provides local trivialisations on open neighbourhoods.
* `LocallyFreeRank.trivialization_rank_eq_locallyFreeRank`: the index set of any local
  trivialisation through a point has cardinality the rank at that point.
* `LocallyFreeRank.locallyFreeRank_eq_mk_generators`: the same identification stated for a
  member of a local-generator presentation.
* `LocallyFreeRank.scheme_stalksNontrivial`: the structure sheaf of a scheme has nonzero
  stalks, so the rank of a locally free sheaf of modules on a scheme is always defined.
* `LocallyFreeRank.restrictIsoFreeOfGeneratingSections` and
  `LocallyFreeRank.isoOverPullbackOpen` exhibit a sheaf of modules as free on an open carrying
  invertible generating sections, and transport such a presentation to an open subscheme;
  `LocallyFreeRank.pullbackOpenIso` is their composite along a member of a presentation.

## Implementation notes

The informal codomain "a natural number or infinity" of the rank function is represented by
`Cardinal`, which retains the exact cardinality of an infinite local basis; the full-support
hypothesis of the source is expressed equivalently as nontriviality of every stalk of the
structure sheaf, `LocallyFreeRank.StalksNontrivial`.

The rank function is obtained from the existential `LocallyFreeRank.exists_locallyConstant_rank`,
so it is `Classical.choice` of a witness and only its specification is available. That
specification is `trivialization_rank_eq_locallyFreeRank`, which pins the value at every point
against every trivialisation through it, and is therefore enough to characterise the function
uniquely.

`restrictIsoFreeOfGeneratingSections` takes the generating sections themselves rather than an
index into a presentation. Phrasing it that way keeps the open a genuine variable, so each of
the three isomorphisms it composes can be ascribed its own type and elaborated on its own; the
same construction stated against the member `q.X i` of a presentation needs an auxiliary
equation and a substitution, and then elaborates as one block whose unifier cost is large.

`hasSheafify_overOpens` and `wEqualsLocallyBijective_overOpens` are stated for a variable open and
applied by name: the site `Over W` has its objects and its morphisms in different universes, so the
instances are found through essential smallness, and instance search for them at a *compound* open
— a member `q.X i` of a local-generator presentation — exhausts the synthesis budget. With the open
a genuine variable the same search succeeds at once, and the result then transports to any open.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The one-element type is equivalent to `Fin 1`. -/
def punitEquivFinOne : PUnit.{u + 1} ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

/-- The free sheaf of modules on an index type of cardinality `r` is finite locally free of
rank `r`. -/
theorem SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv {X : Scheme.{u}} (I : Type u)
    (r : ℕ) (e : I ≃ Fin r) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (_root_.SheafOfModules.free (R := X.ringCatSheaf) I) r :=
  SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u, u, u}
    (M := _root_.SheafOfModules.free (R := X.ringCatSheaf) I) (r := r)
    ⟨(_root_.SheafOfModules.free.generatingSections (R := X.ringCatSheaf) I).localGeneratorsData,
      inferInstance, fun _ ↦ ⟨e⟩⟩

/-- The structure sheaf of a scheme, viewed as a module over itself, is finite locally free of
rank `1`: it is the free module on a one-element index type. -/
theorem SheafOfModules.isFiniteLocallyFreeOfRank_unit (X : Scheme.{u}) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (_root_.SheafOfModules.unit X.ringCatSheaf) 1 :=
  let e : _root_.SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅
      _root_.SheafOfModules.unit X.ringCatSheaf :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} ↦ _root_.SheafOfModules.unit X.ringCatSheaf)
  SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} e
    (SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv PUnit.{u + 1} 1 punitEquivFinOne)

end AlgebraicGeometry

namespace Stacks.Morphisms

end Stacks.Morphisms

namespace LocallyFreeRank

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}

/-- The trivialisation carried by a member of the local-generator data of a locally free sheaf
of modules: on `q.X i` the restriction of `F` is isomorphic to the free sheaf on the index type
of the `i`-th family of generators. -/
noncomputable def trivializationOfLocalGenerators
    (F : _root_.SheafOfModules.{u} (toRingSheaf X O))
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u} F) (hq : q.IsLocallyFreeData) (i : q.I) :
    Trivialization X (toRingSheaf X O) F (q.X i) := by
  haveI : IsIso (q.generators i).π := hq.isIso i
  let U := q.X i
  let R := toRingSheaf X O
  let E := U.sheafOfModulesEquivOver R
  refine ⟨(q.generators i).I, ?_⟩
  exact (_root_.SheafOfModules.mapFreeIso E.functor (q.generators i).I
      (U.sheafOfModulesEquivOverUnit R) ≪≫
    E.functor.mapIso (asIso (q.generators i).π) ≪≫
    restrictModIsoOver X U R F).symm

/-! ### Free presentations on opens of a scheme -/

section Scheme

variable {S : Scheme.{u}}

end Scheme

end LocallyFreeRank

end
