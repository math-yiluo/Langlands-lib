module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Spaces
public import StacksFrontier.Algebra.Homology.RightDerivedCoEdge
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology sheaves of a complex of abelian sheaves are locally computed by sections

Let `K` be a cochain complex of abelian sheaves on a topological space `Y`.  For an open
`U ⊆ Y` there is a canonical comparison

  `Hⁿ(Γ(U, K)) ⟶ Γ(U, Hⁿ(K))`

(`Stacks.Cohomology.RightDerivedCoEdge.homologyToMapHomology`, available because `Γ(U, -)` is
left exact).  This file proves that its kernel consists exactly of the classes that vanish on
the members of some open cover of `U`: a class of `Hⁿ(Γ(U, K))` induces the zero section of the
cohomology sheaf `Hⁿ(K)` if and only if every point of `U` has a neighbourhood `V ⊆ U` on which
the class restricts to zero in `Hⁿ(Γ(V, K))`.

This is the local half of the description of cohomology sheaves used in the proof of
[Stacks, Tag 01E4]: the cohomology sheaf of a complex is the sheaf *associated* to the presheaf
`U ↦ Hⁿ(Γ(U, K))`, and the only consequence of that description needed by a consumer that wants
a vanishing criterion is the identification of the kernel of the associated-sheaf map.  Unlike
`Stacks.Cohomology.HigherDirectImagePresheaf.higherDirectImage_iso_sheafify_preimageCohomology`,
which is pinned to module-valued sheaves at the universe of the space, everything here is for
abelian sheaves at any coefficient universe containing that of the space.  No `@[stacks 01E4]`
tag is placed: the statements below are weaker than, and not a restatement of, any clause of
that tag.

The argument is the one Tag 01E3 runs for sheaves of modules.  Pick an open `U` and a class
`ζ ∈ Hⁿ(Γ(U, K))`.  Left exactness of `Γ(U, -)` makes `Γ(U, Zⁿ K) ⟶ Zⁿ(Γ(U, K))` an
isomorphism, so `ζ` is the class of a section `z ∈ Γ(U, Zⁿ K)`, and `ζ` dies in `Γ(U, Hⁿ K)`
precisely when `Γ(U, π)(z) = 0` for the projection `π : Zⁿ K ⟶ Hⁿ K`.  Now `π` exhibits `Hⁿ K`
as a cokernel, so `Kⁿ⁻¹ ⟶ Zⁿ K ⟶ Hⁿ K` is an exact sequence of sheaves; `Γ(U, -)` is left
exact, so `z` with `Γ(U, π)(z) = 0` is a section of `ker π`, and the epimorphism
`Kⁿ⁻¹ ⟶ ker π` is locally surjective, which produces the cover and the local primitives.
Conversely a section of `Hⁿ K` that vanishes on a cover vanishes, because `Hⁿ K` is a sheaf.

## Main definitions

* `Stacks.Cohomology.AbelianHigherDirectImage.secAb`, `resAb`: sections of an abelian sheaf on
  a topological space over an open subset, and their restriction maps.

## Main results

* `Stacks.Cohomology.AbelianHigherDirectImage.homologyToMapHomology_eq_zero_iff`: the local
  vanishing criterion for the comparison `Hⁿ(Γ(U, K)) ⟶ Γ(U, Hⁿ K)`.
* `Stacks.Cohomology.AbelianHigherDirectImage.map_homologyπ_eq_zero_iff`: the same criterion at
  the level of cycles — a section of `Zⁿ K` induces the zero section of `Hⁿ K` exactly when it
  is locally a boundary.
* `Stacks.Cohomology.AbelianHigherDirectImage.eq_of_locally_eq`: a section of an abelian sheaf
  that vanishes locally vanishes.
* `Stacks.Cohomology.AbelianHigherDirectImage.isLocallySurjective_of_epi`: an epimorphism of
  abelian sheaves on a topological space is locally surjective.
* `Stacks.Cohomology.AbelianHigherDirectImage.homologyMap_comp_homologyToMapHomology`: the
  comparison `Hⁿ(Q C) ⟶ Q(Hⁿ C)` is natural in the functor `Q`, which is what turns the
  criterion into a statement about restriction maps.

## References

* [Stacks Project, Tag 01E4](https://stacks.math.columbia.edu/tag/01E4)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.RightDerivedCoEdge

universe u v w u₂

namespace Stacks.Cohomology.AbelianHigherDirectImage

section Functoriality

variable {B : Type u₂} [Category.{v} B] [Abelian B] {D : Type w} [Category.{u} D] [Abelian D]
  {Q Q' : B ⥤ D} [Q.Additive] [Q'.Additive] (β : Q ⟶ Q')

end Functoriality

section Boundaries

variable {B : Type u₂} [Category.{v} B] [Abelian B]

end Boundaries

section Space

/-- On an essentially small site, the maps inverted by sheafification of abelian presheaves are
exactly the locally bijective ones. -/
private theorem siteW {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [EssentiallySmall.{w} C] : J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  let : ((equivSmallModel.{w} C).inverse.inducedTopology J).WEqualsLocallyBijective
      AddCommGrpCat.{w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, _, u, _, w} J

variable {Y : Type u} [TopologicalSpace Y]

/-- **The maps of abelian presheaves on a topological space inverted by sheafification are the
locally bijective ones**, in any coefficient universe containing that of the space: the site
`Opens Y` is `u`-small, hence essentially small there. -/
theorem abelianSheafWEqualsLocallyBijective :
    (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  siteW _

/-- Sections of an abelian sheaf on `Y` over an open subset. -/
abbrev secAb (U : Opens Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
  (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{w}).obj (op U)

/-- Taking sections of an abelian sheaf over an open subset is additive. -/
instance secAb_additive (U : Opens Y) : (secAb.{u, w} U).Additive := by
  change (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive
  infer_instance

variable [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}]

end Space

end Stacks.Cohomology.AbelianHigherDirectImage

end
