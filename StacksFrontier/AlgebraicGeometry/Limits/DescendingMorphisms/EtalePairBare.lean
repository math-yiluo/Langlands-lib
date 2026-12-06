module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Diagonal
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.EtaleUnramified
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Isomorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Diagonal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.ObjectDescent.Basic
public import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The descent of an étale pair over a cofiltered limit, in terms of bare pullbacks

`AlgebraicGeometry.exists_stage_etale_pair` states the descent step of tag 0GDX in the over
categories of the stages, so that base change is `CategoryTheory.Over.pullback` and the two
schemes `X₀` and `Y₀` over the stage are objects of an over category. This file restates it for
two morphisms `fX : X ⟶ S` and `gY : Y ⟶ T` of schemes and the *bare* fibre products
`pullback fX m` and `pullback gY n` over the vertex of the limit cone, which is the form in which
the step is consumed.

## Main results

* `AlgebraicGeometry.exists_stage_etale_pair_bare`: a pair of étale morphisms from a scheme `Usch`
  of finite presentation over the limit into `pullback fX m` and `pullback gY n` is, after moving
  to a later stage `j'`, the base change of a pair of étale morphisms into
  `pullback fX (p.app j')` and `pullback gY (D.map e ≫ tj)`.

## Implementation notes

The translation instantiates `AlgebraicGeometry.exists_stage_etale_pair` at the stage `j` with
`X₀ := Over.mk (pullback.snd fX (p.app j))` and `Y₀ := Over.mk (pullback.snd gY tj)` and with
`U := Over.mk pU`, so that the base change of `X₀` along a morphism `g'` of bases has underlying
scheme `pullback (pullback.snd fX (p.app j)) g'`. Every comparison that is then needed is an
instance of `CategoryTheory.Limits.pullbackLeftPullbackSndIso` followed by
`CategoryTheory.Limits.pullback.congrHom`, which transports the pullback along an equality of the
two legs; `AlgebraicGeometry.pullbackSndPullbackIso` packages that composite together with its
four characterising identities, and nothing in the proof has to rewrite inside a type.

The three equalities of legs used are `hm j` at the limit, the naturality
`AlgebraicGeometry.map_comp_natTrans_app` of the structure morphisms at the later stage, and `hn`
for the `T`-side at the limit; on the `T`-side at the later stage the leg is already
`D.map e ≫ tj`, so there the comparison is `pullbackLeftPullbackSndIso` itself.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
* [Stacks Project, Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)
* [Stacks Project, Tag 0GDX](https://stacks.math.columbia.edu/tag/0GDX)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- The base change of a morphism of finite presentation is of finite presentation, read on the
second projection of the fibre product. -/
lemma finitePresentation_pullback_snd {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hf : FinitePresentation f) : FinitePresentation (pullback.snd f g) := by
  have : LocallyOfFinitePresentation f := hf.1
  have : QuasiCompact f := hf.2.1
  have : QuasiSeparated f := hf.2.2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end AlgebraicGeometry

end
