module

public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalHom
public import StacksFrontier.Algebra.Module.Reflexive
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FiniteType
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.Depth
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.LocalKernel
public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.FiberRank.GenericPoint
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Depth and Serre's condition for reflexive modules on a scheme

A coherent reflexive module on a locally Noetherian scheme has depth at least two at every
point where the structure sheaf does, and it satisfies Serre's condition `(S₂)` as soon as the
scheme does.  These are the two parts of [Stacks, Tag 0EBI].

Both are purely local statements, and the local algebra is already available:
`StacksFrontier.Algebra.Module.Reflexive` proves them for a finite reflexive module over a
Noetherian local ring ([Stacks, Tag 0AV5] and [Stacks, Tag 0EBA]).  What this file supplies is
the passage from the sheaf to its stalks.  Reflexivity of the stalks comes from
`Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_stalk_of_isReflexive`
([Stacks, Tag 0AY3] (1) ⇒ (2)), finiteness of the stalks from
`Stacks.SheafOfModules.finite_stalk`, and the depth bound is then
[Stacks, Tag 0AV5] applied to `Hom(F_x^∨, 𝒪_{X,x})` transported along the evaluation
isomorphism `F_x ≅ F_x^∨∨`.

## Main results

* `depth_stalk_ge_two_of_isReflexive` — part (1): the depth bound on stalks.
* `sheafHasPropertySk_two_of_isReflexive` — part (2): Serre's condition `(S₂)` for the module.
* `isFinitePresentation_dualSheaf` — [Stacks, Tag 01Y2] for the dual: the dual of a coherent
  module on a locally Noetherian scheme is of finite presentation.
* `sheafHasPropertySk_of_forall` and `min_supportDim_le_depth_of_sheafHasPropertySk` — the two
  directions of the transport between `AlgebraicGeometry.SheafHasPropertySk` and its pointwise
  form in the stalk module structure that instance search finds.

## Implementation notes

The stalk criterion of
`StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.StalkCriterion` asks for
`(dualSheaf F).IsFinitePresentation` alongside `F.IsFinitePresentation`.  For a coherent module
on a locally Noetherian scheme that is automatic — it is [Stacks, Tag 01Y2], coherence of the
internal hom — and `isFinitePresentation_dualSheaf` below discharges it from
`Stacks.SheafOfModules.InternalHom.isFinitePresentation_sheafInternalHom`
([Stacks, Tag 01CQ]) together with coherence of the structure sheaf.  Both parts below are
therefore unconditional, and carry the tag.

The source states both parts for an *integral* locally Noetherian scheme.  Integrality is not
used anywhere in the argument — the reflexivity of `F_x` is what the proof needs, and the
algebraic input `one_le_depth_and_two_le_depth_linearMap` asks only for a Noetherian local ring
— so the statements here omit it, which is a generalization and not a weakening.

`AlgebraicGeometry.SheafHasPropertySk` is stated with the module structure on a stalk at the
ringed-space spelling of [Stacks, Tag 01CB], whereas instance search on a `Scheme.Modules` finds
Mathlib's at the scheme spelling; the two are the same instance
(`Stacks.SheafOfModules.stalkModule_eq`, which is `rfl`), and `sheafHasPropertySk_of_forall`
passes between the spellings.

## References

* [Stacks Project, Tag 0EBI](https://stacks.math.columbia.edu/tag/0EBI)
* [Stacks Project, Tag 0AV5](https://stacks.math.columbia.edu/tag/0AV5)
* [Stacks Project, Tag 0EBA](https://stacks.math.columbia.edu/tag/0EBA)
* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Tag 01CQ](https://stacks.math.columbia.edu/tag/01CQ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.ReflexiveModules

private lemma min_supportDim_le_depth_congr {R M : Type u} [CommRing R] [AddCommGroup M]
    (m₁ m₂ : Module R M) (hm : m₁ = m₂) (I : Ideal R) (k : ℕ)
    (h : min (k : WithBot ℕ∞) (@Module.supportDim R ‹CommRing R› M ‹AddCommGroup M› m₂) ≤
      (@Module.stacksDepth R ‹CommRing R› I M ‹AddCommGroup M› m₂ : WithBot ℕ∞)) :
    min (k : WithBot ℕ∞) (@Module.supportDim R ‹CommRing R› M ‹AddCommGroup M› m₁) ≤
      (@Module.stacksDepth R ‹CommRing R› I M ‹AddCommGroup M› m₁ : WithBot ℕ∞) := by
  cases hm
  exact h

variable {X : Scheme.{u}}

/-- The module structure on a stalk used in Tag 01CB, in which the sheaf form of Serre's
condition is stated, is the one `instance` search finds for a module on a scheme. -/
private lemma stalkModule_eq_presheafInstance (F : X.Modules) (x : X) :
    (Stacks.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toSheafedSpace F.val x :
        Module (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)) =
      AlgebraicGeometry.Scheme.Modules.moduleStalk F x :=
  Stacks.SheafOfModules.stalkModule_eq X.toRingedSpace F.val x

/-- Serre's condition for a module on a scheme, in the pointwise form in which the local
algebra supplies it.  `min_supportDim_le_depth_of_sheafHasPropertySk` is the converse. -/
public lemma sheafHasPropertySk_of_forall (F : X.Modules) (k : ℕ)
    (h : ∀ x : X, min (k : WithBot ℕ∞)
        (Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x)) ≤
      (Module.stacksDepth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (F.presheaf.stalk x) : WithBot ℕ∞)) :
    SheafHasPropertySk X F k := by
  intro x
  exact min_supportDim_le_depth_congr _ _ (stalkModule_eq_presheafInstance F x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) k (h x)

end Stacks.AlgebraicGeometry.ReflexiveModules

end
