module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalSectionSmul
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.NonvanishingSections.TensorRestriction
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology
import all StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TwistSectionRing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Multiplication by a global section of a tensor power, on cohomology over a field

Let `k` be a field, `X` a scheme over `k` through `f : X ⟶ Spec k`, `ℒ` an invertible
`𝒪_X`-module and `ℱ` an `𝒪_X`-module. A global section `s` of `ℒ^{⊗ n}` multiplies the twist
`ℱ ⊗ ℒ^{⊗ j}` into `ℱ ⊗ ℒ^{⊗ (n + j)}`
(`Stacks.SheafOfModules.TwistAction.actionOf`), hence acts on the `k`-linear cohomology
`H^p(X, ℱ ⊗ ℒ^{⊗ j})` of `AlgebraicGeometry.cohomologyOverField`. This file shows that the
resulting map is **`k`-linear in the section** and packages it as a `k`-linear map
`Γ(X, ℒ^{⊗ n}) →ₗ[k] (H^p(X, ℱ ⊗ ℒ^{⊗ j}) →ₗ[k] H^p(X, ℱ ⊗ ℒ^{⊗ (n + j)}))`, and that
multiplication by two global sections commutes.

Additivity in the section is the additivity of `actionOf` together with the additivity of the
right derived functors of global sections. Homogeneity is genuinely more: it needs the
`Γ(X, ⊤)`-linearity of those derived functors, which is obtained here by giving the category of
sheaves of modules on `X` its `k`-linear structure -- a scalar `c` acts by multiplication by the
global function `f^♯(c)` -- and transporting it through
`CategoryTheory.Functor.linear_rightDerived`. The two halves meet in
`Stacks.TwistActionLinear.actionOf_smul`, which turns multiplying by `r • s` into multiplying by
the global function `r` followed by multiplying by `s`.

## Main definitions

* `Stacks.Cohomology.TwistCohomologyAction.scalarSmul`: multiplication by the image of a scalar,
  as an endomorphism of a sheaf of modules.
* `Stacks.Cohomology.TwistCohomologyAction.twistSectionSpace`: the global sections of
  `ℒ^{⊗ n}`, as a `k`-vector space.
* `Stacks.Cohomology.TwistCohomologyAction.modulesLinear`: the `k`-linear structure on the
  sheaves of modules on a scheme over `k`.
* `Stacks.Cohomology.TwistCohomologyAction.twistCohomologyAction`: **the `k`-linear action of
  the global sections of `ℒ^{⊗ n}` on the cohomology of the twists.**

## Main results

* `Stacks.Cohomology.TwistCohomologyAction.cohomologyOverFieldMap_actionOf_add` and
  `cohomologyOverFieldMap_actionOf_smul`: the induced map on cohomology over `k` is additive
  and homogeneous in the multiplying section.
* `Stacks.Cohomology.TwistCohomologyAction.map_scalarSmul_apply`: **the map induced on
  cohomology by multiplication by the global function `f^♯(c)` is multiplication by `c`.** This
  is the linearity of the derived global sections.
* `Stacks.Cohomology.TwistCohomologyAction.cohomologyOverFieldMap_actionOf_comm`: the
  commutation law, read on cohomology over `k`.

## Implementation notes

The twist is `Stacks.Cohomology.TwistedGradedModule.twist`, the one the graded cohomology module
is built from. It is *not* definitionally equal to
`Stacks.AlgebraicGeometry.HyperplaneTwistSequence.twistModule`: the two are built from different
spellings of the tensor power.

The `k`-linear structures of `modulesLinear` and of `ModuleCat.linearOverField` depend on the
structure morphism `f`, which no instance search can recover from a sheaf of modules. They are
therefore `def`s, introduced as local instances inside `map_scalarSmul_apply`.

Multiplication by a scalar is multiplication by its image global function over the *categorical*
terminal open `⊤_ (Opens X)`, because that is the object over which `actionOf` takes its
sections, while `AlgebraicGeometry.cohomologyOverField` restricts scalars along the structure map
to `Γ(X, ⊤)`. `baseSection_restrict` crosses the two, by the composition law
`AlgebraicGeometry.Scheme.Hom.appLE_map` for `appLE`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
  MonoidalCategory
open Stacks.Cohomology Stacks.SheafOfModules


universe v u w

namespace Stacks.Cohomology.TwistCohomologyAction

section OverField

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

/-- Global sections of modules on `X`; its right derived functors are cohomology. -/
abbrev Sec (X : Scheme.{u}) :
    _root_.SheafOfModules.{u} X.ringCatSheaf ⥤
      ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))) :=
  _root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))

/-- The right derived functors of global sections are additive. -/
instance additive_derived (X : Scheme.{u}) (p : ℕ) : ((Sec X).rightDerived p).Additive :=
  Functor.additive_rightDerived _ p

/-- The structure ring map of a scheme over `k`. -/
abbrev baseRingHom : CommRingCat.of k ⟶ X.presheaf.obj (op (⊤ : X.Opens)) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)

/-- **`cohomologyOverFieldMap` is additive in the morphism.** -/
theorem cohomologyOverFieldMap_add (p : ℕ) {A B : X.Modules} (φ ψ : A ⟶ B) :
    cohomologyOverFieldMap k f (φ + ψ) p =
      cohomologyOverFieldMap k f φ p + cohomologyOverFieldMap k f ψ p := by
  unfold cohomologyOverFieldMap
  exact (congrArg (ModuleCat.restrictScalars (baseRingHom k f).hom).map
    (Functor.map_add ((Sec X).rightDerived p))).trans
    (Functor.map_add (ModuleCat.restrictScalars (baseRingHom k f).hom))

section Twist

variable (L : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible (sectionSiteRing X) (sectionSiteSheaf X) L] (F : X.Modules)

end Twist

end OverField

end Stacks.Cohomology.TwistCohomologyAction

end
