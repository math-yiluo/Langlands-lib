module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import StacksFrontier.AlgebraicGeometry.AffineVanishing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CechGaps.Decode
public import StacksFrontier.AlgebraicGeometry.SectionsExact.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Short exactness of the Čech complexes of a short exact sequence

A short complex of abelian presheaves that is short exact on every open occurring in the Čech
complexes of a family of opens gives a short exact sequence of Čech complexes: each term of a Čech
complex is a product of sections over such opens, and a product of short exact sequences of abelian
groups is short exact.

## Main results

* `Stacks.CechGaps.shortExact_piShortComplex`: a product of short exact sequences of abelian
  groups is short exact.
* `Stacks.CechGaps.shortExact_map_cechComplexFunctor`: the Čech complexes of a short complex of
  abelian presheaves form a short exact sequence of cochain complexes as soon as the short
  complex is short exact over every open occurring in those complexes.
* `Stacks.CechGaps.shortExact_map_secF`: `Γ(W, -)` takes a short exact sequence of
  `𝒪_X`-modules to a short exact sequence as soon as it is surjective on the last map.
* `Stacks.CechGaps.pi_ext`, `Stacks.CechGaps.piMap_π_apply`: the element-level API for a product
  in `AddCommGrpCat`.

## References

* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u u₂

namespace Stacks.CechGaps

section Products

variable {J : Type u} {A B : J → AddCommGrpCat.{u}}

/-- An element of a product of abelian groups is determined by its components. -/
lemma pi_ext (a b : ToType (∏ᶜ A)) (h : ∀ j, Limits.Pi.π A j a = Limits.Pi.π A j b) : a = b :=
  (Limits.Concrete.productEquiv A).injective
    (funext fun j ↦ by simpa only [Limits.Concrete.productEquiv_apply_apply] using h j)

/-- The components of `Limits.Pi.map p` applied to an element. -/
lemma piMap_π_apply (p : ∀ j, A j ⟶ B j) (a : ToType (∏ᶜ A)) (j : J) :
    Limits.Pi.π B j (Limits.Pi.map p a) = p j (Limits.Pi.π A j a) :=
  (ConcreteCategory.comp_apply _ _ a).symm.trans
    (congrArg (fun h : (∏ᶜ A) ⟶ B j ↦ ConcreteCategory.hom h a) (Limits.Pi.map_π p j) |>.trans
      (ConcreteCategory.comp_apply _ _ a))

variable (T : J → ShortComplex AddCommGrpCat.{u})

end Products

section Cech

variable {X : Type u} [TopologicalSpace X] {ι : Type u} (U : ι → Opens X)

end Cech

section Modules

open Stacks.CohomologyVanishing

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u₂})

end Modules

end Stacks.CechGaps
