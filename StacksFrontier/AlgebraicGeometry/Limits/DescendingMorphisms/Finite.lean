module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Affine
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite morphisms descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of quasi-compact and quasi-separated schemes
with affine transition morphisms. If a morphism over one stage is locally of finite type and
becomes finite after base change to the limit, then it is already finite after base change to some
later stage.

## Main results

* `AlgebraicGeometry.exists_isFinite_baseChange_of_isLimit` descends finiteness of a morphism from
  the inverse limit to a finite stage.

## Implementation notes

The indexing category for descent is essentially small relative to the scheme universe,
expressing the set-sized inverse systems in the source.

Schemes over the chosen stage are represented by objects of its over category, and base change is
`CategoryTheory.Over.pullback`. A morphism `i ⟶ i₀` represents a stage later than `i₀` in the
cofiltered indexing category. This generalizes the directed indexing set in the source.

Since a finite morphism is affine, the descent of affineness reduces the statement to a morphism
which is already affine over the chosen stage; an affine open covering of its target then reduces
it further to a morphism of affine schemes. There the global sections of the stages form a
filtered colimit of rings, each stage map is of finite type with generators coming from one stage,
and finiteness of a ring map descends along such a colimit.

Finiteness is the affine-target property that the source is affine and the induced map of global
sections is a finite ring map. The two consequences of this description used below are that
finiteness is local at the target, and that over an affine target it is exactly that conjunction.

## References

* [Stacks Project, Tag 01ZO](https://stacks.math.columbia.edu/tag/01ZO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

/-! ### Finiteness as an affine-target property -/

/-- A morphism of schemes is finite exactly when it is affine and, over every affine open of the
target, the induced map of sections is a finite ring map. -/
private lemma hasAffineProperty_isFinite :
    HasAffineProperty (@IsFinite) (affineAnd RingHom.Finite) :=
  (HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
      RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan).mpr
    (fun f ↦ by simp [isFinite_iff])

/-- Finiteness of a morphism of schemes is local at the target. -/
public lemma isZariskiLocalAtTarget_isFinite :
    IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _ hasAffineProperty_isFinite

/-! ### Finiteness in a directed colimit of rings -/

/-! ### The affine case -/

/-! ### Reduction to the affine case -/

/-! ### Descending finiteness -/

end AlgebraicGeometry
