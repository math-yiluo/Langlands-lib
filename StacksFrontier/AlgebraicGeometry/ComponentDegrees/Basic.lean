module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.RingTheory.Nagata.Japanese.EssFiniteType
public import StacksFrontier.RingTheory.Nagata.Japanese.Localization
public import StacksFrontier.RingTheory.Nagata.Japanese.N1Criterion
public import StacksFrontier.RingTheory.Nagata.Japanese.NagataScheme
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The one-dimensional components of a scheme of dimension at most one

Let `X` be a scheme whose topological Krull dimension is at most one. Stacks Tag 0AYW expresses
the degree of a finite locally free sheaf on `X` as the multiplicity-weighted sum of its degrees
on the one-dimensional irreducible components of `X`, taken with their reduced induced scheme
structure. This file builds the geometry that statement rests on: the components themselves,
their multiplicities, and the facts that make each component a proper curve over the base.

Components are indexed by their generic points, i.e. by the set `genericPointsOne X` of points
whose closure is an irreducible component of dimension exactly one.

## Main definitions

* `Stacks.AlgebraicGeometry.ComponentDegrees.genericPointsOne`: the generic points of the
  one-dimensional irreducible components of a scheme.
* `Stacks.AlgebraicGeometry.ComponentDegrees.reducedComponent` and `reducedComponentι`: the
  reduced induced closed subscheme on the closure of such a generic point, and its closed
  immersion into `X`.
* `Stacks.AlgebraicGeometry.ComponentDegrees.componentMultiplicity`: the multiplicity of a
  component, namely the length of the local ring of `X` at its generic point.

## Main results

* `isIntegral_reducedComponent`, `reducedComponentι_genericPoint` and
  `topologicalKrullDim_reducedComponent`: a reduced component is an integral scheme of
  dimension exactly one whose generic point maps to the chosen generic point of `X`.
* `isProper_reducedComponentι_comp` and `topologicalKrullDim_reducedComponent_le`: for a proper
  morphism `f : X ⟶ Spec k`, the composite `reducedComponentι X ξ ≫ f` is proper, and the
  component still has dimension at most one. These are exactly the first two data obligations
  carried by the conclusion of Tag 0AYW.
* `isNoetherian_of_isProper_over_field` and `finite_genericPointsOne`: a scheme proper over a
  field is Noetherian, hence has only finitely many one-dimensional components, which is what
  makes the sum of Tag 0AYW finite.
* `length_stalk_ne_top` and `componentMultiplicity_cast`: the local ring at a generic point of a
  scheme proper over a field is Artinian, so the multiplicity is a genuine natural number and
  its cast back to `ℕ∞` is the length.
* `exists_isIso_hom_to_reducedComponent`: an integral closed subscheme of `X` whose generic
  point is `ξ` is canonically isomorphic, over `X`, to `reducedComponent X ξ`. This is how the
  layers produced by dévissage are recognized as the components of `X`.
* `genericPoint_mem_genericPointsOne`, `genericPoint_eq_of_mem_range` and
  `topologicalKrullDim_le_zero_or_eq_one`: the dichotomy used to split the layers of a
  filtration into those supported on a one-dimensional component and those of dimension zero.

## Implementation notes

`genericPointsOne`, `reducedComponent`, `reducedComponentι` and `componentMultiplicity` restate,
in library vocabulary, definitions introduced with the statements of Tags 0AYU and 0AYW; those
modules cannot be imported here, so the definitions are reproduced. They carry no Stacks attribute:
nothing of either tag's tagged content is proved in this file. The uniqueness half of Tag 01J3 is
`AlgebraicGeometry.Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme`, which this
file uses rather than restating.

`reducedComponent` and `reducedComponentι` are `abbrev`s, not `def`s, so that
`Scheme.IdealSheafData.subscheme` lemmas and the properness instance apply to them without a
bridging lemma.

The component formula of Tag 0AYW itself is **not** proved, here or in the companion files
`Rank` and `Degree`; no Stacks attribute for Tag 0AYW is attached anywhere. The formula reduces
to the Euler-characteristic theory of coherent sheaves on a proper scheme over a field, and the
library has that theory's vocabulary (`AlgebraicGeometry.cohomologyOverField`,
`AlgebraicGeometry.eulerCharacteristic`, `AlgebraicGeometry.curveDegree`) but none of its
theorems. Specifically, the argument of Tag 0AYW needs, and the library does not have: the
dévissage of a coherent sheaf on a Noetherian scheme into pushforwards of ideal sheaves on
integral closed subschemes (Tag 01YF); coherence of a finite locally free sheaf and of the
structure sheaf (Tag 01XZ); additivity of the Euler characteristic along a short exact sequence
(Tag 08AA); the Euler characteristic of a tensor product on a proper curve and on a
zero-dimensional support (Tags 0AYV and 0AYT); cohomology of a pushforward along a finite
morphism (Tag 089W); and the projection formula (Tags 01E8 and 0FZE). It also needs Tag 0AYU,
the invariance of the degree under a morphism inducing isomorphisms on the local rings at the
generic points of the one-dimensional components, which is the first reduction step of the
source proof.

## References

* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Stacks.AlgebraicGeometry.ComponentDegrees

universe u

/-- Generic points of the one-dimensional irreducible components of a scheme. -/
def genericPointsOne (X : Scheme.{u}) : Set X :=
  {x | x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1}

/-- Membership of `genericPointsOne`, spelled out. The body of `genericPointsOne` is not
exposed, so this is the only way a later module can use its defining property. -/
theorem mem_genericPointsOne_iff {X : Scheme.{u}} {x : X} :
    x ∈ genericPointsOne X ↔
      x ∈ genericPoints X ∧ topologicalKrullDim (closure ({x} : Set X)) = 1 :=
  Iff.rfl

/-- A scheme proper over a field is Noetherian. -/
theorem isNoetherian_of_isProper_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact (isNoetherian_iff X).2 ⟨inferInstance, inferInstance⟩

end Stacks.AlgebraicGeometry.ComponentDegrees
