module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Topology.Sheaves.Module
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedApproximation
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.StrictlyPerfectCone
import StacksFrontier.Topology.Sheaves.Cohomology.StrictlyPerfect.LocalNullHomotopy
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Derived morphisms out of a strictly perfect complex are locally morphisms of complexes

Let `X` be a ringed space and let `ℰ`, `ℱ` be complexes of `𝒪_X`-modules with `ℰ` strictly
perfect. Stacks 08C9 says that (1) every morphism `ℰ ⟶ ℱ` in the derived category is, on an open
neighbourhood of each point of `X`, induced by a morphism of complexes, and (2) a morphism of
complexes whose image in the derived category vanishes is null-homotopic on an open neighbourhood
of each point.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_derived_eq_zero` is Stacks 08C9
  part (2).
* `AlgebraicGeometry.RingedSpace.exists_local_complex_map` is Stacks 08C9 part (1).
* `AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy_restrictModules` is Stacks 08C8 in
  the `restrictModules` idiom, obtained from the slice-idiom form by transport along
  `AlgebraicGeometry.RingedSpace.restrictModulesIsoOverComp`, which identifies
  `AlgebraicGeometry.RingedSpace.restrictModules` with restriction to the slice `Over U` of the
  site of opens of `X` followed by the equivalence
  `AlgebraicGeometry.RingedSpace.overToRestricted`.
* `AlgebraicGeometry.RingedSpace.overToRestricted_preservesFiniteLimits` and
  `AlgebraicGeometry.RingedSpace.overToRestricted_preservesFiniteColimits`: that equivalence is
  exact.
* `CochainComplex.nonempty_homotopy_zero_of_lift_homotopy_id`: an additive functor sends a
  morphism to a null-homotopic one as soon as the morphism is killed by a map which the functor
  makes split up to homotopy.
* `CochainComplex.exists_homotopy_lift_of_comp_natIso` transports a lift up to homotopy along an
  identification `Φ ⋙ T ≅ Ψ` of additive functors.
* `CategoryTheory.Functor.mapDerivedCategory_map_eq_of_lift`: for an exact functor `R`, a lift up
  to homotopy of `R(γ)` through `R(f)` represents the image under `R` of the left fraction
  `Q(γ) ≫ Q(f)⁻¹`.

Part (1) is assembled from `AlgebraicGeometry.RingedSpace.exists_local_lift_of_left_fac`, which
is its geometric half, and `AlgebraicGeometry.RingedSpace.exists_local_complex_map_of_instances`,
which is the statement with the exactness of restriction taken from the ambient instances rather
than bundled into the conclusion. The split is not cosmetic: the statement of part (1) mentions
`CategoryTheory.Functor.mapDerivedCategory` under a binder for the open subset, and elaborating
it consumes most of a declaration's heartbeat budget, so the work has to happen in declarations
whose own statements are cheap.

## Implementation notes

The two parts of Stacks 08C9 are stated in the two idioms in which restriction to an open subset
appears in this development, each matching the way the part is used.

Part (2) is stated in the *slice* idiom `SheafOfModules.overFunctor`, like Stacks 08C6, 08C7 and
08C8, because a null homotopy is all it asserts and no abelian structure on the restricted
category is involved.

Part (1) is stated in the `restrictModules` idiom — the pushforward to the ringed space
`X.restrict U.isOpenEmbedding`, in which Stacks 08CB phrases pseudo-coherence — because it speaks
of the derived category of the open subspace, through `CategoryTheory.Functor.mapDerivedCategory`
and `CategoryTheory.Functor.mapDerivedCategoryFactors`. That needs the restricted category to be
abelian with a chosen derived category, which is available for the ringed space
`X.restrict U.isOpenEmbedding` and not for the slice `Over U` of the site of opens of `X`.

The bridge between the two idioms is paid exactly once, in
`AlgebraicGeometry.RingedSpace.restrictModulesIsoOverComp`: restriction to the open
subspace *is* restriction to the slice followed by Mathlib's equivalence
`TopologicalSpace.Opens.sheafOfModulesEquivOver`, and the identification is `Iso.refl`, because
`StrictlyPerfect.structureSheafOfRings (X.restrict U.isOpenEmbedding)` is
`U.sheafRestrict.obj (StrictlyPerfect.structureSheafOfRings X)` and the morphism of sheaves of
rings that `AlgebraicGeometry.RingedSpace.restrictModules` pushes forward along is the identity.
Mathlib has this compatibility only at the level of schemes, and proves it under a backward
compatibility flag; here it is a reflexivity isomorphism, and
`CategoryTheory.Functor.mapHomologicalComplexCompIso` propagates it to complexes. The
corresponding *equality* of the two functors on complexes is not usable: deciding it exhausts
the heartbeat budget, so the isomorphism is what gets used.

The one point needing care is that the two descriptions of the restricted category — the
`𝒪`-modules of the ringed space `X.restrict U.isOpenEmbedding` and the sheaves of modules over
`U.sheafRestrict.obj 𝒪_X` — are definitionally equal but not syntactically so, and typeclass
resolution unfolds only at reducible transparency. That is why the equivalence is given a name,
`AlgebraicGeometry.RingedSpace.overToRestricted`, whose type is written with the
first description: every instance below is then stated and found in one and the same spelling,
and the passage to the other one happens only inside `exact`, at default transparency.

Exactness of restriction follows from the identification: restriction to the slice preserves
finite limits (`SheafOfModules.overFunctor_preservesFiniteLimits`) and, being the pushforward
along the identity morphism of sheaves of rings, has a left adjoint, so it preserves finite
colimits; an equivalence preserves both.

Universes: the statements are at `AlgebraicGeometry.RingedSpace.{u, u}` with `𝒪_X`-modules in
universe `u`, which is the generality in which `StrictlyPerfect.OXMod` and
`StrictlyPerfect.IsStrictlyPerfect` are defined. The derived category of `X` and the derived
categories of its open subspaces are hypotheses with independent universes.

`AlgebraicGeometry.RingedSpace.restrictModules` is polymorphic in the module universe, and that
universe is not determined by its two explicit arguments, so every occurrence of it in a
statement starts out carrying a universe metavariable. In the two statements that mention
`CategoryTheory.Functor.mapDerivedCategory` the module universe is therefore written out,
`restrictModules.{u, u} X U`: the surrounding statement forces it to be `u` anyway, but the
instances that `CategoryTheory.Functor.mapDerivedCategory` needs — additivity and the two halves
of exactness — are found before the unification that would fix it, and some of them are stated
at `restrictModules.{u, u}` and some polymorphically, so instance search runs on a goal with an
unsolved universe and exhausts its heartbeats instead of resolving the coercions in the
statement.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace CochainComplex

universe v₁ v₂ v₃ u₁ u₂ u₃

end CochainComplex

namespace CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

end CategoryTheory

namespace AlgebraicGeometry.RingedSpace

universe u d d'

variable {X : RingedSpace.{u, u}}

-- The additivity of the equivalence `AlgebraicGeometry.RingedSpace.overToRestricted` between
-- modules on the slice site `Over U` and modules on the restricted ringed space is the theorem
-- `AlgebraicGeometry.RingedSpace.overToRestricted_additive`, which carries only a
-- `local instance` attribute, so it is registered globally here.
attribute [instance] overToRestricted_additive

/-- An equivalence preserves finite colimits. -/
public instance overToRestricted_preservesFiniteColimits (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteColimits (overToRestricted X U) :=
  inferInstanceAs (PreservesFiniteColimits
    (U.sheafOfModulesEquivOver (structureSheafOfRings X)).functor)

-- The statements below mention `CategoryTheory.Functor.mapDerivedCategory` of a restriction to
-- an open subspace, so they need both halves of the exactness of restriction as instances rather
-- than as plain theorems.
attribute [instance] restrictModules_preservesFiniteLimits
attribute [instance] restrictModules_preservesFiniteColimits

end AlgebraicGeometry.RingedSpace

end
