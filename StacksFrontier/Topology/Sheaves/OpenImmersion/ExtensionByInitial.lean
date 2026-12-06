module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extension by an initial object along an open immersion

Let `X` be a topological space and let `j : U → X` be the inclusion of an open subset.
For a category `C` with an initial object `e` and a presheaf `F` on `U` with values in
`C`, the *extension of `F` by `e`* is the presheaf on `X` given by

* `V ↦ F(V)` when `V ⊆ U`,
* `V ↦ e` when `V ⊄ U`,

with the obvious restriction maps. When `C` admits sheafification, the extension by `e`
of a sheaf on `U` is the sheafification of this presheaf.

## Main definitions

* `TopCat.Presheaf.extendByInitial`: the presheaf `j_{p!} F` above.
* `TopCat.Presheaf.extendByInitialFunctor`: `j_{p!}` as a functor `PSh(U) ⥤ PSh(X)`.
* `TopCat.Presheaf.restrictToOpen`: the restriction functor `j_p : PSh(X) ⥤ PSh(U)`,
  `(j_p G)(W) = G(j(W))`.
* `TopCat.Presheaf.extendByInitialSheafify`: the sheafification `j_!` of `j_{p!}`.
* `TopCat.Presheaf.extendByInitialSheaf`: `j_! : Sh(U) ⥤ Sh(X)`.

The restriction functor `j^{-1} : Sh(X) ⥤ Sh(U)` on sheaves is Mathlib's
`TopologicalSpace.Opens.sheafRestrict`.

## Main results

* `TopCat.Presheaf.extendByInitialAdjunction`: `j_{p!}` is left adjoint to `j_p`.
* `TopCat.Presheaf.extendByInitialSheafAdjunction`: `j_!` is left adjoint to `j^{-1}`.
* `TopCat.Presheaf.restrictExtendByInitialIso`: `j_p ∘ j_{p!} ≅ 𝟭`, i.e. the extension by
  `e` of a presheaf on `U` restricts back to that presheaf.
* `TopCat.Presheaf.restrictExtendByInitialSheafIso`: `j^{-1} ∘ j_! ≅ 𝟭`, the same statement
  for sheaves.
* `TopCat.Presheaf.extendByInitialSheafFullyFaithful`: `j_!` is fully faithful.
* `TopCat.Presheaf.mem_essImage_extendByInitialSheaf_iff`: for sheaves of sets, the essential
  image of `j_!` consists exactly of the sheaves with empty stalks at all points outside `U`;
  with full faithfulness this is
  `TopCat.Presheaf.extendByInitialSheaf_full_faithful_and_mem_essImage_iff`.
* `TopCat.Presheaf.ExtensionByInitial.isInitialStalkExtendByInitial` and
  `TopCat.Presheaf.isInitialStalkExtendByInitialSheafify`: the stalk of `j_{p!}F`, resp. of
  `j_!F`, at a point outside `U` is an initial object (`∅` for sheaves of sets, and a zero
  object when `C` has one, which is `TopCat.Presheaf.isZero_stalk_extendByInitialSheafify`).
* `TopCat.Presheaf.ExtensionByInitial.stalkExtendByInitialIso` and
  `TopCat.Presheaf.stalkExtendByInitialSheafifyIso`: at a point of `U` the stalk of `j_{p!}F`,
  resp. of `j_!F`, is the stalk of `F`.

Since the zero object of a category of algebraic structures (abelian groups, modules over
a ring, …) is in particular initial, this covers the classical *extension by zero*.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TopCat.Presheaf

namespace ExtensionByInitial

variable {C : Type u} [Category.{v} C] [HasInitial C] {X : TopCat.{w}} (U : Opens X)

end ExtensionByInitial

open ExtensionByInitial

variable {C : Type u} [Category.{v} C] [HasInitial C] {X : TopCat.{w}} (U : Opens X)

namespace ExtensionByInitial

variable {U}

variable (U)

end ExtensionByInitial

namespace ExtensionByInitial

end ExtensionByInitial

/-! ### Restriction as a left adjoint

For an open immersion `j`, restriction sits in an adjoint triple `j_! ⊣ j^{-1} ⊣ j_*`, and the
pushforward `j_*` is fully faithful. -/

section Pushforward

namespace ExtensionByInitial

end ExtensionByInitial

end Pushforward

section Sheafify

variable [HasWeakSheafify (Opens.grothendieckTopology X) C]

namespace ExtensionByInitial

end ExtensionByInitial

end Sheafify

/-! ### Stalks of the extension by an initial object -/

section Stalks

variable {C : Type u} [Category.{v} C] [HasInitial C] [HasColimits.{v} C] {X : TopCat.{v}}
  (U : Opens X)

namespace ExtensionByInitial

end ExtensionByInitial

section SheafifyStalks

variable [HasTerminal C] [HasWeakSheafify (Opens.grothendieckTopology X) C]

namespace ExtensionByInitial

/-- **Sheafification does not change stalks.** The unit `P ⟶ P^#` of the sheafification
adjunction induces an isomorphism on every stalk. -/
noncomputable def stalkSheafifyIso (P : Presheaf C X) (x : X) :
    P.stalk x ≅
      stalk ((sheafToPresheaf (Opens.grothendieckTopology X) C).obj
        ((presheafToSheaf (Opens.grothendieckTopology X) C).obj P)) x := by
  have h : IsIso ((stalkFunctor C x).map
      ((sheafificationAdjunction (Opens.grothendieckTopology X) C).unit.app P)) := by
    rw [sheafificationAdjunction_unit_app]
    exact stalkFunctor_map_unit_toSheafify_isIso x C P
  exact @asIso _ _ _ _ _ h

end ExtensionByInitial

end SheafifyStalks

end Stalks

/-! ### The essential image of `j_!` for sheaves of sets -/

section EssImage

variable {X : TopCat.{u}} (U : Opens X)

namespace ExtensionByInitial

end ExtensionByInitial

end EssImage

end TopCat.Presheaf
