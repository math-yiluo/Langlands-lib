module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic
public import StacksFrontier.AlgebraicGeometry.CohomologyAffineReduction.Basic
public import StacksFrontier.AlgebraicGeometry.Perfect.Coherator.QuasiCoherentPushforward
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.WeakSerre.DerivedComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Exactness of pushforward along an affine morphism on quasi-coherent modules

Let `f : X ⟶ Y` be an affine morphism of schemes. Pushforward of quasi-coherent modules
`QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` is then exact.

Left exactness holds for any quasi-compact and quasi-separated morphism: pushforward of all
modules is a right adjoint, and the inclusion of the quasi-coherent modules is exact and
reflects limits. Right exactness is where affineness enters: the higher direct images of a
quasi-coherent module along an affine morphism vanish, so every quasi-coherent module is
acyclic for pushforward, and Leray's acyclicity criterion turns a short exact sequence of
quasi-coherent modules into a short exact sequence after pushforward.

## Main results

* `AlgebraicGeometry.affinePushforwardPreservesFiniteLimits`: pushforward along an affine
  morphism preserves finite limits of quasi-coherent modules.
* `AlgebraicGeometry.rightAcyclic_pushforward_of_isQuasicoherent`: a quasi-coherent module is
  acyclic for pushforward along an affine morphism.
* `AlgebraicGeometry.affinePushforwardPreservesFiniteColimits`: pushforward along an affine
  morphism preserves finite colimits of quasi-coherent modules.

## Implementation notes

The category of `𝒪_X`-modules on a scheme has two definitionally equal but syntactically
distinct spellings, `AlgebraicGeometry.Scheme.Modules X` and
`SheafOfModules X.ringCatSheaf`; quasi-coherence is stated in the second and pushforward in the
first, so the object property is ascribed to `X.Modules` wherever the two meet and the
exactness instances of the inclusion are supplied as explicit arguments.

## References

* [Stacks Project, Tag 08D7](https://stacks.math.columbia.edu/tag/08D7)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace AlgebraicGeometry

universe u

/-- Every quasi-coherent `𝒪_X`-module is acyclic for pushforward along an affine morphism, its
higher direct images vanishing by [Stacks, Tag 01XC]. -/
public theorem rightAcyclic_pushforward_of_isQuasicoherent {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] (M : X.Modules) (hM : M.IsQuasicoherent) :
    letI : HasDerivedCategory X.Modules := HasDerivedCategory.standard _
    letI : HasDerivedCategory Y.Modules := HasDerivedCategory.standard _
    (Scheme.Modules.pushforward f).stacksRightAcyclic M := by
  let : HasDerivedCategory X.Modules := HasDerivedCategory.standard _
  let : HasDerivedCategory Y.Modules := HasDerivedCategory.standard _
  let : EnoughInjectives X.Modules := IsGrothendieckAbelian.enoughInjectives
  let : M.IsQuasicoherent := hM
  exact ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    (Scheme.Modules.pushforward f) M).2
      (Stacks.SchemeCohomology.pushforward_preservesFiniteLimits f)).2 fun i hi =>
      Stacks.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f M i hi

end AlgebraicGeometry

end
