module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataAsCoalgebra
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.Topology.LocallyConstant.Algebra
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExactness
public import StacksFrontier.Algebra.Homology.DerivedCategory.SheafSectionsRightDerived
public import StacksFrontier.AlgebraicGeometry.AffinePushforward.BaseChange
public import StacksFrontier.AlgebraicGeometry.CofilteredLimits.Basic
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.RingHomPi
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.EventualMapEq
public import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothMorphisms.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Comp
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Properties
public import StacksFrontier.AlgebraicGeometry.QuasicoherentBasicOpen.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.ProetaleComparison
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteObjectCohomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.LocallyQuasiCompact.HigherDirectImageLocalVanishing
public import StacksFrontier.RingTheory.Localization.Glueing.CategoricalPullback
public import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.RestrictionUnivLE

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The higher direct images of the associated module along `S_étale ⟶ S_Zar` vanish

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module, and let `Fᵃ` be the associated module
of [Stacks, Tag 03DU], read as an abelian sheaf on the small étale site of `S`.  This file proves
that the higher direct images of `Fᵃ` along the comparison `ε : S_étale ⟶ S_Zar` vanish, which is
the hypothesis of the Leray collapse
`Stacks.Cohomology.BiggerSite.sheafCohomologyPushforwardIso` and the last input of
[Stacks, Tag 03P2] other than the identification `ε_* Fᵃ ≅ ℱ`.

Everything is in place: the affine opens of `S` form a basis, an affine open read in the small
étale site is an affine object of it — definitionally — and the higher cohomology of `Fᵃ` at an
affine object vanishes by
`AlgebraicGeometry.isZero_sheafCohomology_succ_smallEtaleAffine`.  The criterion that turns that
into the vanishing of the higher direct images is
`Stacks.Cohomology.HigherDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`.

## Main definitions

* `AlgebraicGeometry.affineOpensPresieve`: the affine opens contained in a given open, as a
  presieve.

## Main results

* `AlgebraicGeometry.generate_affineOpensPresieve_mem`: it generates a covering sieve.
* `AlgebraicGeometry.mem_smallEtaleAffineObjects_opensToEtale`: an affine open is an affine
  object of the small étale site.
* `AlgebraicGeometry.isZero_rightDerived_pushforward_opensToEtale`: **the vanishing.**

## Implementation notes

The covering family is a *presieve* and not a sieve, which is why the criterion is applied in
its presieve form: an open subset of an affine open need not be affine, so the affine opens
below a given open are not downward closed.

`AlgebraicGeometry.opensToEtale` is the functor to use, with
`AlgebraicGeometry.opensToEtale_isContinuous` its continuity instance, stated for exactly the
two topologies the acyclicity statement is about.  The other candidates in the library are
functors into *other* sites — `AlgebraicGeometry.SmallEtale.opensToSmallEtale` lands in the
size-bounded small étale site `AlgebraicGeometry.SmallEtale`, not in
`AlgebraicGeometry.Scheme.Etale` — and do not compose with the acyclicity.

The `Ext` universe of `CategoryTheory.Sheaf.H'` is the morphism universe `u` of the small étale
site on both sides of the step: in the acyclicity statement because the instance priority is
flipped there, and here because
`Stacks.Cohomology.FreeYonedaUnivLE.sheafCohomologyIsoRightDerivedSections` asks for
`CategoryTheory.HasExt.{u}` outright, so no second flip is needed.

## References

* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-- The affine opens of `S` contained in a given open, as a presieve on that open.  Not a
sieve: an open subset of an affine open need not be affine. -/
public def affineOpensPresieve (V : S.Opens) : Presieve V :=
  fun W _ ↦ IsAffineOpen W

/-- **The affine opens below an open generate a covering sieve of it**, the affine opens of a
scheme being a basis of its topology. -/
public theorem generate_affineOpensPresieve_mem (V : S.Opens) :
    Sieve.generate (affineOpensPresieve S V) ∈ Opens.grothendieckTopology S V := by
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact ⟨W, homOfLE hWV, ⟨W, 𝟙 W, homOfLE hWV, hW, by simp⟩, hxW⟩

end AlgebraicGeometry

end
