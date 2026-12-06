module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import StacksFrontier.Homology.Perfect.FibreCriterion.FibreCohomologyVanishing
public import StacksFrontier.Algebra.Homology.ProjectiveDimension.Criteria
public import StacksFrontier.Homology.HomologyColimit
public import StacksFrontier.Homology.Perfect.Basic
public import StacksFrontier.Homology.PseudoCoherent.Characterization
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedFunctorsOnDerivedCategories

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Projective amplitude in the derived category of a ring

Let `R` be a ring and let `D(R)` be the derived category of `R`-modules. An object of `D(R)` has
*projective amplitude in `[a, b]`* when it is represented by a complex of projective `R`-modules
whose terms vanish outside the degrees `a, …, b`. This module records the consequences of
projective amplitude for morphisms out of such an object, the splittings of a bounded above object
into two canonical truncations that Ext vanishing in a single degree produces, and the recognition
of perfect objects of bounded Tor amplitude among pseudo-coherent objects.

## Main definitions

* `StacksDraft.ProjectiveAmplitude.HasProjectiveAmplitude`: projective amplitude in `[a, b]`.

## Main results

* `StacksDraft.ProjectiveAmplitude.hom_eq_zero_and_existsUnique_iso_biprod` ([stacks 0BCG]):
  morphisms out of an object of projective amplitude in `[a, b]` into an object with cohomology
  vanishing from `a` on are zero, and the associated distinguished triangles split, uniquely
  under the stronger vanishing hypothesis.
* `StacksDraft.ProjectiveAmplitude.existsUnique_iso_biprod_truncations_of_ext_map_injective`
  ([stacks 0G97]): a bounded above object whose `Ext^{-a}` preserves injectivity of module maps
  splits uniquely as `τ_{≤ a}K ⊞ τ_{≥ a + 1}K`, the second factor having projective amplitude in
  `[a + 1, b]` for some `b`.
* `StacksDraft.ProjectiveAmplitude.existsUnique_iso_biprod_truncations_of_ext_vanishing`
  ([stacks 0G98]): the same statement with `τ_{≤ a - 1}K` in place of `τ_{≤ a}K`, under the
  stronger hypothesis that `Ext^{-a}(K, M)` vanishes for every module `M`.
* `StacksDraft.ProjectiveAmplitude.hasProjectiveAmplitude_iff_perfect_iff_ext_vanishing`
  ([stacks 0G9A]): for a pseudo-coherent object, projective amplitude in `[a, b]`, perfectness
  with Tor amplitude in `[a, b]`, and three Ext and cohomology vanishing criteria tested on
  finitely presented modules are all equivalent.

## Implementation notes

A representative of an object of `D(R)` is recorded by an isomorphism from the image of a cochain
complex under the localization functor `DerivedCategory.Q`; since `Iso` is data rather than a
proposition, the existential records `Nonempty` of it. Support in `[a, b]` is expressed by the
strict bounds `CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE`. Tor amplitude in
`[a, b]` is recorded by `StacksDraft.Perfect.HasFlatRepresentative`, which by [stacks 0654] is
precisely Tor amplitude and, unlike the derived-tensor formulation, makes sense when the carrier
universe of the modules is independent of the universe of the ring. Vanishing of an Ext group is
expressed by its underlying type being a subsingleton, and a module is placed in degree zero
before being fed to Ext.

Two auxiliary developments are carried out here as private lemmas, because the tagged results above
rest on them:

* the Ext characterization of projective amplitude, [stacks 0A5P], as
  `hasProjectiveAmplitude_iff_ext_vanishing`;
* the compatibility of Ext out of a pseudo-coherent object with filtered colimits,
  [stacks 0G8W], as `colimit_ext_comparison_isIso_of_lt_and_mono`, together with the presenting
  system realizing an arbitrary module as a filtered colimit of finitely presented modules.

`HasProjectiveAmplitude` is the definition of [stacks 0A5N]; it is stated here at source strength
but deliberately left untagged, since that tag is not realized by this module.

## References

* [Stacks Project, Tag 0A5N](https://stacks.math.columbia.edu/tag/0A5N)
* [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P)
* [Stacks Project, Tag 0BCG](https://stacks.math.columbia.edu/tag/0BCG)
* [Stacks Project, Tag 0G8W](https://stacks.math.columbia.edu/tag/0G8W)
* [Stacks Project, Tag 0G97](https://stacks.math.columbia.edu/tag/0G97)
* [Stacks Project, Tag 0G98](https://stacks.math.columbia.edu/tag/0G98)
* [Stacks Project, Tag 0G9A](https://stacks.math.columbia.edu/tag/0G9A)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open Stacks.HomologyColimit

namespace StacksDraft.ProjectiveAmplitude

universe w v u

/-- An object of `D(R)` has **projective amplitude in `[a, b]`** if it is represented by a
complex of projective `R`-modules whose terms vanish outside the degrees `a, …, b`. -/
def HasProjectiveAmplitude {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  ∃ P : CochainComplex (ModuleCat.{v} R) ℤ,
    Nonempty (DerivedCategory.Q.obj P ≅ K) ∧
      (∀ i : ℤ, Module.Projective R (P.X i)) ∧
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b

section BiproductSplitting

attribute [local instance] HasDerivedCategory.standard

end BiproductSplitting

/-!
### Detecting projective amplitude by Ext vanishing

The results of this section are [stacks 0A5P]. They are proved here as private lemmas because
the splitting lemmas below rest on them; see the module documentation.
-/

section ExtVanishing

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

open StacksDraft.ProjectiveDimension (ext_vanishes_of_hasProjectiveAmplitude


)

end ExtVanishing

/-! ### Splitting off a truncation -/

section Splitting

attribute [local instance] HasDerivedCategory.standard

end Splitting

/-!
### Ext out of a pseudo-coherent object and filtered colimits

The results of this section are [stacks 0G8W]. They are proved here as private lemmas because
the recognition theorem below rests on them; see the module documentation.
-/

section FilteredColimits

open CategoryTheory.Localization Opposite

attribute [local instance] HasDerivedCategory.standard

end FilteredColimits

/-!
### Every module is a filtered colimit of finitely presented modules

The system below is indexed by pairs consisting of a finite set of generators and a finite set of
relations among them; it realizes an arbitrary module as a filtered colimit of finitely presented
modules. Together with [stacks 0G8W] this reduces Ext vanishing against all modules to Ext
vanishing against finitely presented ones.
-/

section FinitePresentationColimit

attribute [local instance] HasDerivedCategory.standard

end FinitePresentationColimit

/-! ### Recognizing perfect complexes of bounded projective amplitude -/

section ProjectiveAmplitudeCriterion

attribute [local instance] HasDerivedCategory.standard

end ProjectiveAmplitudeCriterion

end StacksDraft.ProjectiveAmplitude
