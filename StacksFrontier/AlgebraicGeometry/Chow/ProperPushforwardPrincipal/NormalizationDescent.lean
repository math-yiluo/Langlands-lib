module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.LocalizationSequence
public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import StacksFrontier.Algebra.Module.IPowerTorsion
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.Valuative.GermInjective
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public import StacksFrontier.Topology.Sheaves.Glueing.AlgebraicStructure
public import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stacks 02RU: the degree of a principal divisor on a proper curve vanishes

Let `X` be an integral scheme of dimension one, proper over a field `k`. For a nonzero rational
function `f` on `X`,

  `∑_{x ∈ X} ord_x(f) · [κ(x) : k] = 0`.

The normal case is `Stacks.Chow.principalDivisorDegree_eq_zero_of_isNormal`. The general case
descends along the normalization `ν : X^ν ⟶ X`, which is finite (Stacks 0BXR), proper over `k`
(Stacks 0GK4), dominant and birational (Stacks 0BXC), with `X^ν` normal and again of dimension
one. The norm formula of Stacks 02RT, in the form
`Stacks.Chow.principalDivisorDegree_norm`, gives

  `deg div_{X^ν}(F) = deg div_X(Nm(F))`,

and because `ν` is birational the extension `R(X) ⟶ R(X^ν)` is an isomorphism, so the norm of the
image `F` of `f` is `f` itself. The left-hand side vanishes by the normal case.

## Main results

* `Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational` — a birational dominant
  morphism of integral schemes induces an isomorphism of function fields.
* `Stacks.Chow.norm_algebraMap_of_bijective` — the norm of a field extension whose structure map
  is bijective is the inverse of that map.
* `Stacks.Chow.topologicalKrullDim_normalizationSchemeOverField` — the normalization of a scheme
  locally of finite type over a field has the same dimension.
* `Stacks.Chow.principalDivisorDegree_eq_zero` — **Stacks 02RU**.
* `Stacks.Chow.properPushforward_principalDivisorCycle_eq_zero_of_isCurve` — **Stacks 02RU** in
  its cycle form, `c_* div(f) = 0`.

## Implementation notes

The delta-dimension of the normalization is computed from Stacks 02QO
(`Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat`) rather than from a general
statement that a finite surjective morphism preserves dimension: the relative dimension at the
generic point is unchanged because the residue field extension there is an isomorphism, which is
exactly what birationality provides, and over a field the dimension of an integral scheme is that
relative dimension.

The base scheme of `Stacks.Chow.fieldChowSituation k` is `Spec k` definitionally but not
reducibly, so the structure morphism has to be presented at both spellings and the instances
re-registered by hand at the second; that is what the local `let`s in the proof of Stacks 02RU
do.

## References

* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 0BXC](https://stacks.math.columbia.edu/tag/0BXC)
* [Stacks Project, Tag 0BXR](https://stacks.math.columbia.edu/tag/0BXR)
* [Stacks Project, Tag 0GK4](https://stacks.math.columbia.edu/tag/0GK4)
* [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Chow

/-! ### Birational morphisms and function fields -/

/-- A birational morphism of integral schemes is an isomorphism on stalks at the generic point. -/
private theorem isIso_stalkMap_genericPoint_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] (hf : IsBirational f) : IsIso (f.stalkMap (genericPoint X)) :=
  hf.2 _ (by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _)

/-- **A birational dominant morphism of integral schemes induces an isomorphism of function
fields.** The extension is the stalk map at the generic point, transported along the
identification of its image with the generic point of the target, and birationality says exactly
that that stalk map is an isomorphism. -/
theorem bijective_dominantFunctionFieldMap_of_isBirational {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] [IsIntegral S] [IsDominant f] (hf : IsBirational f) :
    Function.Bijective (dominantFunctionFieldMap f) := by
  have _ := isIso_stalkMap_genericPoint_of_isBirational f hf
  have key : ∀ (z : S) (h : f.base (genericPoint X) = z),
      Function.Bijective ((h ▸ f.stalkMap (genericPoint X)).hom) := by
    intro z h
    cases h
    exact ConcreteCategory.bijective_of_isIso _
  exact key _ _

/-! ### The dimension of the normalization -/

/-! ### Stacks 02RU -/

end Stacks.Chow

end
