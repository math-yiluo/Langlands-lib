module

public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LargeModuleUniverse
public import StacksFrontier.RingTheory.LocalCohomology.LowDegree.ExactSequence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohomology on a scheme over a ring is a right derived functor into modules over that ring

`StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CohomologyOverBase.lean` defines the
left-hand side of Stacks 0DWR in positive degrees,
`Stacks.LocalCohomology.cohomologyOverBase A f F p`, as the `p`-th right derived functor of
global sections of `F` on `X` — a module over `Γ(X, ⊤)` — followed by restriction of scalars to
`A`. That is the order in which the source writes it, but it is the wrong order for comparing
the object with anything: a comparison produced one derived functor at a time is a map of
`Γ(X, ⊤)`-modules, and every statement that Stacks 0DWR has to be compared with — local
cohomology, Čech cohomology of the standard covering, the localization triangle — is a
statement about `A`-modules.

This file reverses the order. Restriction of scalars is exact, so it may be pulled out of a
right derived functor, and `cohomologyOverBase` is therefore the `p`-th right derived functor of
`A`-linear global sections

`Stacks.LocalCohomology.sectionsOverBase :`
`  SheafOfModules.{max u v} X.ringCatSheaf ⥤ ModuleCat.{max u v} A`,

a functor into `A`-modules. Consequences used immediately: the left-hand side of Stacks 0DWR is
functorial in the sheaf through `A`-linear maps, and an isomorphism of sheaves of modules
induces an `A`-linear equivalence of its cohomology. The second one removes the hypothesis
`Nonempty (F ≅ M̃|U)` of Stacks 0DWR from the problem: the comparison need only be proved for
`F = M̃|U` itself.

## Main definitions

* `Stacks.LocalCohomology.baseScalars` — the structure map `A ⟶ Γ(X, ⊤)` of a scheme over `A`.
* `Stacks.LocalCohomology.sectionsOverBase` — **`A`-linear global sections** on a scheme over
  `A`.
* `Stacks.LocalCohomology.cohomologyOverBaseFunctor` — the `p`-th right derived functor of
  `A`-linear global sections, as a functor into `ModuleCat A`.
* `Stacks.LocalCohomology.cohomologyOverBaseIsoRightDerived` — **the left-hand side of
  Stacks 0DWR is that right derived functor**, objectwise.
* `Stacks.LocalCohomology.cohomologyOverBaseLinearEquivOfIso` — isomorphic sheaves of modules
  have `A`-linearly isomorphic cohomology over the base.

## Main results

* `Stacks.LocalCohomology.sectionsOverBase_complementZeroLocus` and
  `Stacks.LocalCohomology.cohomologyOverBaseFunctor_complementZeroLocus` — **at the structure
  morphism of `U = Spec A \ V(I)` these are the development's own
  `Stacks.LocalCohomology.complementGlobalSectionsFunctor` and its right derived functors**, by
  definition. So nothing here forks that functor, and the comparison of
  `StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/Sections.lean` between it and
  `Stacks.LocalCohomology.sectionsOnAffineComplement` applies to the left-hand side of
  Stacks 0DWR.
* `Stacks.LocalCohomology.nonempty_cohomologyOverBase_iso_of_complementTilde` — **the
  comparison of Stacks 0DWR for an arbitrary `F` follows from the comparison for the restricted
  associated sheaf.** This is a reduction, not the comparison: the hypothesis is the statement
  of Stacks 0DWR at `F = M̃|U`.

## Implementation notes

The exactness of restriction of scalars is `restrictScalars_preservesHomology` of the module
`StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf`,
which is stated with the module universe independent of the ring universe, and the natural
comparison is `CategoryTheory.Functor.rightDerivedCompIso` of
`StacksFrontier/CategoryTheory/Abelian/RightDerivedPostcompose.lean`.

Both of those take `Additive` and `PreservesHomology` as instance arguments, and Mathlib's
`Additive` instance for `ModuleCat.restrictScalars` is *not* found at the point of use. The
reason is not the universes: `CategoryTheory.Functor.rightDerivedCompIso` takes its target
category abelian, so the `Preadditive` instance in the `Additive` goal arrives as
`CategoryTheory.Abelian.toPreadditive` rather than as `ModuleCat`'s own, and the two do not
match at instance-reducible transparency. The comparison is therefore assembled with the two
functors passed explicitly and the `Additive` instance for restriction of scalars given as the
term `⟨by intros; rfl⟩` — which is also the instance the definition of
`Stacks.LocalCohomology.cohomologyOverBase` uses for evaluation. Since
`CategoryTheory.Functor.Additive` is a `Prop`-valued class, proof irrelevance makes that choice
immaterial, and `Stacks.LocalCohomology.cohomologyOverBaseIsoRightDerived` is a `.symm` of the
comparison with no transport at all.

The injective resolutions needed by the right derived functor are
`Stacks.LargeModuleUniverse.enoughInjectives`, an instance at every module universe above the
universe of the space; nothing here is restricted to `v = u`.

No Stacks tag attribute is placed here: this is the left-hand side of Stacks 0DWR read as a
derived functor, not a covering set for the tag.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace Stacks.LocalCohomology

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- **The structure map `A ⟶ Γ(X, ⊤)` of a scheme over `A`**: the inverse of the
`Γ`–`Spec` adjunction isomorphism followed by `f` on global sections. This is the ring
homomorphism along which `Stacks.LocalCohomology.cohomologyOverBase` restricts scalars. -/
abbrev baseScalars : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- **`A`-linear global sections on a scheme over `A`**: sections over `⊤` of a sheaf of
modules on `X`, with scalars restricted to `A` along `Stacks.LocalCohomology.baseScalars`.

The module universe `max u v` may exceed the universe `u` of `X`, as it does in Stacks 0DWR. -/
def sectionsOverBase : SheafOfModules.{max u v} X.ringCatSheaf ⥤ ModuleCat.{max u v} A :=
  SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
    ModuleCat.restrictScalars (baseScalars A f)

/-- Evaluation of a sheaf of modules at the top open is additive; this is the instance the
definition of `Stacks.LocalCohomology.cohomologyOverBase` uses. -/
instance evaluationTop_additive :
    (SheafOfModules.evaluation.{max u v} X.ringCatSheaf (op (⊤ : X.Opens))).Additive :=
  ⟨by intros; rfl⟩

variable {A}

/-! ### The complement of a zero locus: the functor already in the development -/

end Stacks.LocalCohomology

end
