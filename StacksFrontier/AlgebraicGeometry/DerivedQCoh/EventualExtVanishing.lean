module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.AlgebraicGeometry.AffineVanishingQuasicoherentComplex
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
public import StacksFrontier.AlgebraicGeometry.AffineVanishingBoundedBelow
public import StacksFrontier.AlgebraicGeometry.DerivedAcyclic.Pushforward
public import StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence
public import StacksFrontier.AlgebraicGeometry.Duality.AffineVanishing.UpperBounds
public import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictAdjunction
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Restriction
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.SpecTarget
public import StacksFrontier.AlgebraicGeometry.InductionPrinciple.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleAdjunction
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.AffineSections
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineTilde
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.BaseChange
public import StacksFrontier.RingTheory.Module.DirectLimit.FinitePresentation
public import StacksFrontier.RingTheory.Norm.Projective
public import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.LocallyFreeSite
public import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverRingCatSheaf
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Eventual vanishing of Ext from a finite locally free module

Let `X` be a quasi-compact and quasi-separated scheme and let `E` be an object of
`D^b_{QCoh}(𝒪_X)`, that is, a cohomologically bounded object of `D(𝒪_X)` all of whose cohomology
sheaves are quasi-coherent. Then `Ext^n_{D(𝒪_X)}(ℰ, E) = 0` for every finite locally free
`𝒪_X`-module `ℰ` and every sufficiently large `n`, with a bound that does not depend on `ℰ`.
This is [Stacks, Tag 08EF].

The Ext group is read as the group of morphisms `ℰ ⟶ E⟦n⟧` in `D(𝒪_X)`, with `ℰ` placed in
cohomological degree zero by `DerivedCategory.singleFunctor`, and its vanishing as
subsingletonness of that group. Being bounded with quasi-coherent cohomology is
`DerivedCategoryB.derivedCategoryBBounded (SheafOfModules.isQuasicoherent X.ringCatSheaf)`.

## Main definitions

* `Stacks.DerivedQCoh.HasUniformExtBound` and `Stacks.DerivedQCoh.HasUniformExtBounds`: the
  conclusion of the tag for one object of `D(𝒪_X)`, and for all bounded quasi-coherent objects
  at once, the latter being what the induction runs on.

## Main results

* `Stacks.DerivedQCoh.exists_pos_subsingleton_hom_singleFunctor_of_isFiniteLocallyFree` is the
  tag.
* `Stacks.DerivedQCoh.hasUniformExtBound_spec` is the affine case, on the spectrum of a ring.
* `Stacks.DerivedQCoh.subsingleton_hom_of_cover` is the Mayer--Vietoris step: a morphism group
  in degree `n + 1` over a scheme covered by two opens vanishes once the corresponding groups
  vanish in degree `n + 1` over each of the two opens and in degree `n` over their
  intersection.
* `Stacks.DerivedQCoh.mapDerivedCategoryCongr`, `...Comp` and `...Id`: the functor induced on
  unbounded derived categories by an exact functor is compatible with isomorphisms,
  composition and the identity.

## Implementation notes

**The proof.** Mayer--Vietoris for morphisms in the derived category ([Stacks, Tag 08BW]) says
that if `Y = U ∪ V` and the conclusion holds over `U`, over `V` and over `U ∩ V` with bound
`n₀`, then it holds over `Y` with bound `n₀ + 1`. The induction principle for quasi-compact
opens of a quasi-separated scheme ([Stacks, Tag 08DR]) therefore reduces the tag to the affine
case. On `Spec R` the derived sheafification–sections adjunction of [Stacks, Tag 06Z0]
identifies `Hom_{D(𝒪_X)}(ℰ, E⟦n⟧)` with `Hom_{D(R)}(P, RΓ(X, E)⟦n⟧)`, where `ℰ = P̃` for a
finite projective `R`-module `P`; that group vanishes for `n` beyond the upper bound of
`RΓ(X, E)`, because `P` is projective and sits in degree zero.

**The upper bound on `RΓ`.** That `RΓ(Spec R, -)` does not raise the upper bound of a complex
with quasi-coherent cohomology is [Stacks, Tag 08D4] at `N = 1`, whose hypothesis is affine
Serre vanishing; it is *not* read off the degreewise comparison
`Hⁿ(RΓ(X, E)) ≅ Γ(X, Hⁿ(E))` of [Stacks, Tag 06Z0], which is stated at the locally small
derived category of `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` while
[Stacks, Tag 08BW] is stated at `CategoryTheory.HasDerivedCategory.standard`, and
`HasDerivedCategory` carries the localized category as data. Everything here is at the standard
model, installed with a raised priority because the import closure carries the locally small
instances as global ones and at equal priority instance search picks those for the sheaf
categories while picking `standard` for `ModuleCat`.

**Two spellings of restriction to an open.** [Stacks, Tag 08BW] is stated for the restriction
functor `ExtensionByZeroModules.jStar` of a sheaf of rings on a topological space, while the
induction needs restriction along the inclusion of an open subscheme,
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`. The two are *equal*, not merely isomorphic
— both are the pushforward along the image functor on opens, along the identity morphism of the
restricted sheaf of rings — which is `Stacks.DerivedQCoh.jStar_eq_restrictFunctor`. The
exactness hypotheses of `Stacks.DerivedQCoh.mapDerivedCategory_congr` are explicit arguments
rather than instances, so that the equality can be lifted to the derived categories without
putting a statement about `jStar` into the instance cache, where it would be tried, by
unfolding, against every statement about `restrictFunctor`.

## References

* [Stacks Project, Tag 08EF](https://stacks.math.columbia.edu/tag/08EF)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules
open Stacks.Duality.OpenImmersion (derivedRestrict)

universe u u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

namespace Stacks.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-! ### `mapDerivedCategory` of an isomorphism, a composite and the identity -/

section MapDerivedCategory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

end MapDerivedCategory

/-! ### Restriction of the unbounded derived category along an open immersion -/

/-- Alias of `Stacks.AffineTilde.preservesFiniteLimits_restrictFunctor`. -/
alias preservesFiniteLimits_restrictFunctor :=
    Stacks.AffineTilde.preservesFiniteLimits_restrictFunctor

attribute [local instance] preservesFiniteLimits_restrictFunctor

section Restriction

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

end Restriction

/-! ### The uniform bound as a property of a scheme and a complex -/

/-! ### Transport along an isomorphism of schemes -/

section Transport

variable {A B : Scheme.{u}} (e : A ≅ B)

end Transport

/-! ### Mayer--Vietoris -/

section MayerVietoris

end MayerVietoris

/-! ### The affine case -/

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

end Affine

/-! ### The induction on quasi-compact opens -/

section Induction

attribute [local instance] preservesFiniteLimits_restrictFunctor

end Induction

/-! ### Stacks 08EF -/

end Stacks.DerivedQCoh

end
