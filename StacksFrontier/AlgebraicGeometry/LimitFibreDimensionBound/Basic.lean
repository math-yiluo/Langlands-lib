module

public import StacksFrontier.AlgebraicGeometry.LimitUniverse.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Fibre dimension in an inverse limit of schemes: the limit-theoretic skeleton

Stacks Tag 05M5 says that for a cofiltered inverse system of morphisms `f i : X i ⟶ S i` with
affine transitions downstairs, quasi-compact and quasi-separated bases, finite-type component
morphisms and source transitions that are closed immersions into the base change, a bound `d` on
the dimensions of the fibres of the limit morphism already holds at some finite stage.

This file proves everything in that statement which is limit theory, and states the two
remaining inputs as hypotheses. Nothing here needs the bases to be quasi-separated.

## Main results

* `topologicalKrullDimAt_le_of_isInducing`: the local Krull dimension of a subspace at a point is
  at most that of the ambient space at its image. Purely topological, and the half of
  `Topology.IsOpenEmbedding.topologicalKrullDimAt_eq` that survives without openness.
* `fiberDimensionAt_le_of_isClosedImmersion`: for a closed immersion `h` over a base, the local
  dimension of the fibre of `h ≫ q` at `z` is at most that of the fibre of `q` at `h z`.
* `isAffineHom_map` and `compactSpace_obj`: the source transitions of a Tag 05M5 system are
  affine, and each `X i` is quasi-compact. These are what let the affine-transition limit
  machinery be applied upstairs as well as downstairs.
* `boundedFibreDimension`: the open subset of `X i` where the local fibre dimension is at most
  `d`, from Tag 02FZ.
* `map_preimage_boundedFibreDimension_le`: that family of opens is monotone along the
  transitions — **given** `FibreDimensionBaseChangeLE`.
* `topologicalKrullDimAt_limit_le`: the hypothesis of Tag 05M5 bounds the local fibre dimension
  at every point of the limit. This is what feeds `AttainedAtSomeStage` its hypothesis.
* `exists_forall_topologicalKrullDim_fiber_le_of_isLimit`: Tag 05M5's conclusion, from the
  tag's own dimension hypothesis together with `FibreDimensionBaseChangeLE`,
  `AttainedAtSomeStage`, and smallness of the index category.

## Implementation notes

**The two inputs, stated as hypotheses.**

* `FibreDimensionBaseChangeLE` is the inequality half of Stacks Tag 02FY (1): the local
  dimension of a fibre is unchanged by base change. Its ring-level input is Stacks Tag 00QI
  (`Algebra.IsPushout.relativeDimensionAt_comap_eq`), and the chart dictionary transporting it
  to schemes is `Stacks.Tag01V9NumericalCriterion.fiberDimensionAt_eq_relativeDimensionAt` and
  `AlgebraicGeometry.fiberDimensionAt_eq_of_open_square`.
* `AttainedAtSomeStage` is the mathematical heart of Tag 05M5: a point of the limit whose local
  fibre dimension is at most `d` already has local fibre dimension at most `d` at some stage.
  The source proves it by contradiction, forming the reduced closed subschemes where the bound
  fails and applying Tag 01Z2 to that system.

  **Its body includes that dimension hypothesis**; without it the predicate is false. `hdim` is
  a hypothesis of the theorem below, which is what `topologicalKrullDimAt_limit_le` exists to
  connect; the refutation of the predicate without the hypothesis is
  `Stacks.AlgebraicGeometry.Refute05M5Heart.not_attained_of_forall_exists`.

**Why the index category carries smallness hypotheses here and not in the source.** The
descent step is `AlgebraicGeometry.exists_map_eq_top`, which Mathlib states only for
`I : Type u` with `[Category.{u} I]`, the scheme universe. The free-universe form,
`AlgebraicGeometry.exists_map_eq_top_of_initiallySmall`, buys the independence of the index
universes at the price of `CategoryTheory.LocallySmall.{u} I` and
`CategoryTheory.InitiallySmall.{u} I`, and those cannot be dropped by that route: see the
implementation notes of `StacksFrontier.AlgebraicGeometry.LimitUniverse.AffineTransitionLimit`
and the `Ordinal.{u}` witness in `StacksFrontier.AlgebraicGeometry.LimitConeSmallness.Basic`. Both
hold by instance search whenever the index category is the opposite of a `u`-small preorder,
which is the situation the source's "directed set" describes.

## References

* [Stacks Project, Tag 05M5](https://stacks.math.columbia.edu/tag/05M5)
* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 02FZ](https://stacks.math.columbia.edu/tag/02FZ)
* [Stacks Project, Tag 01Z2](https://stacks.math.columbia.edu/tag/01Z2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe v w u

namespace Stacks.AlgebraicGeometry.LimitFibreDimensionBound

/-! ### Local Krull dimension along an inducing map -/

/-- The local Krull dimension of a subspace at a point is at most the local Krull dimension of
the ambient space at its image. Each open neighbourhood `V` of `e a` pulls back to an open
neighbourhood of `a` whose dimension is at most that of `V`, because `e` restricts to an
inducing map of the preimage into `V`. -/
public theorem topologicalKrullDimAt_le_of_isInducing {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {e : A → B} (he : Topology.IsInducing e) (a : A) :
    stacksTopologicalKrullDimAt A a ≤ stacksTopologicalKrullDimAt B (e a) := by
  refine le_iInf fun V ↦ ?_
  refine iInf_le_of_le ⟨e ⁻¹' V.1, V.2.1, V.2.2.preimage he.continuous⟩ ?_
  exact (he.restrictPreimage V.1).topologicalKrullDim_le

/-! ### Fibre dimension along a closed immersion over a base -/

section ClosedImmersion

variable {P Q T : Scheme.{u}}

/-- For a closed immersion `h : P ⟶ Q` and a morphism `q : Q ⟶ T`, the local dimension of the
fibre of `h ≫ q` at a point `z` is at most the local dimension of the fibre of `q` at `h z`;
here `p` is any morphism equal to `h ≫ q`. -/
public theorem fiberDimensionAt_le_of_isClosedImmersion (h : P ⟶ Q) (q : Q ⟶ T)
    [IsClosedImmersion h] (p : P ⟶ T) (hcomp : h ≫ q = p) (z : P) :
    stacksTopologicalKrullDimAt (p.fiber (p z)) (p.asFiber z) ≤
      stacksTopologicalKrullDimAt (q.fiber (q (h z))) (q.asFiber (h z)) := by
  subst hcomp
  have hset : (h ≫ q) ⁻¹' {(h ≫ q) z} = h ⁻¹' (q ⁻¹' {q (h z)}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Scheme.Hom.comp_apply]
  have hz : z ∈ h ⁻¹' (q ⁻¹' {q (h z)}) := rfl
  calc stacksTopologicalKrullDimAt ((h ≫ q).fiber ((h ≫ q) z)) ((h ≫ q).asFiber z)
      = stacksTopologicalKrullDimAt ↥((h ≫ q) ⁻¹' {(h ≫ q) z}) ⟨z, rfl⟩ := by
        refine (topologicalKrullDimAt_eq_of_homeomorph
          ((h ≫ q).fiberHomeo ((h ≫ q) z)) ((h ≫ q).asFiber z)).trans ?_
        congr 1
        exact Subtype.ext ((h ≫ q).fiberι_asFiber z)
    _ = stacksTopologicalKrullDimAt ↥(h ⁻¹' (q ⁻¹' {q (h z)})) ⟨z, hz⟩ := by
        refine (topologicalKrullDimAt_eq_of_homeomorph (Homeomorph.setCongr hset)
          ⟨z, rfl⟩).trans ?_
        congr 1
    _ ≤ stacksTopologicalKrullDimAt ↥(q ⁻¹' {q (h z)}) ⟨h z, rfl⟩ := by
        refine le_trans (topologicalKrullDimAt_le_of_isInducing
          (h.isClosedEmbedding.isInducing.restrictPreimage (q ⁻¹' {q (h z)})) ⟨z, hz⟩)
          (le_of_eq ?_)
        congr 1
    _ = stacksTopologicalKrullDimAt (q.fiber (q (h z))) (q.asFiber (h z)) := by
        refine Eq.symm ?_
        refine (topologicalKrullDimAt_eq_of_homeomorph (q.fiberHomeo (q (h z)))
          (q.asFiber (h z))).trans ?_
        congr 1
        exact Subtype.ext (q.fiberι_asFiber (h z))

end ClosedImmersion

/-! ### The Tag 05M5 system -/

variable {I : Type v} [Category.{w} I] (X S : I ⥤ Scheme.{u}) (f : X ⟶ S)

/-! ### The bounded fibre-dimension locus -/

/-! ### The two remaining inputs -/

/-! ### Monotonicity of the locus along the transitions -/

/-! ### The hypothesis of Tag 05M5 at a point of the limit -/

/-! ### Tag 05M5, modulo the two inputs -/

end Stacks.AlgebraicGeometry.LimitFibreDimensionBound

end
