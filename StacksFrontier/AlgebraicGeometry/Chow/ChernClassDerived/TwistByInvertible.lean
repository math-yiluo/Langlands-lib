module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GeneratedByGlobalSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorFiniteness
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary
public import StacksFrontier.AlgebraicGeometry.ColimitClose.Basic
public import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineComparisonTransport
public import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.DerivedRestrictCounit
public import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeTFAE
public import StacksFrontier.AlgebraicGeometry.Modules.RestrictFree
public import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.LocallyFiniteCohomology
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.QuasicoherentCohomology
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffineDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.Scheme.BaseChange.Points
public import StacksFrontier.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.CategoryTheory.Sites.Localization.RingedSiteLocalization
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.PseudoCoherent.Coherent
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.LocalTorAmplitude
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistFlatness
public import StacksFrontier.AlgebraicGeometry.Perfect.DerivedStalk.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.RestrictHomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import StacksFrontier.Homology.KFlat.BifunctorSingleSecondFactor
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Twisting an object of the derived category by an invertible module

Let `X` be a scheme and `ℒ` an invertible `𝒪_X`-module. For `E` in `D(𝒪_X)` the object
`E ⊗ ℒ` of chapter 42 of the Stacks Project is the derived tensor product `E ⊗^L_{𝒪_X} ℒ[0]`.
Since `ℒ` is flat, `ℒ[0]` is K-flat, so on a complex `P` it is computed by the termwise tensor
product `P^n ⊗_{𝒪_X} ℒ`; and it commutes with derived pullback, by Stacks 079U and because the
derived pullback of the K-flat complex `ℒ[0]` is the termwise pullback `(f^*ℒ)[0]`.

These facts together show that twisting by `ℒ` preserves the condition of Stacks 0F9E (1)
under which the Chern classes of `E` are defined: an envelope `f : Y ⟶ X` with `Lf^*E`
represented by a locally bounded complex `P` of finite locally free `𝒪_Y`-modules gives the
same envelope with `Lf^*(E ⊗ ℒ)` represented by `P ⊗ f^*ℒ`, which is again locally bounded and
finite locally free, of the same ranks. This is the reduction used in the proof of Stacks 0FAF.

## Main definitions

* `Stacks.Chow.derivedTwist` — the twist `E ⊗^L ℒ[0]` of an object `E` of `D(𝒪_X)`.
* `Stacks.Chow.twistComplex` — the termwise twist `P^n ⊗ ℒ` of a complex of `𝒪_X`-modules.
* `Stacks.Chow.EnvelopePresentation.twist` — the twist of an envelope presentation of `E`, an
  envelope presentation of `E ⊗ ℒ` on the same envelope.

## Main results

* `Stacks.Chow.derivedTwistQIso` — `Q(P) ⊗^L ℒ[0] ≅ Q(P ⊗ ℒ)`.
* `Stacks.Chow.derivedPullbackDerivedTwistIso` — `Lf^*(E ⊗^L ℒ[0]) ≅ Lf^*E ⊗^L (f^*ℒ)[0]`.
* `Stacks.Chow.isLocallyBoundedFiniteLocallyFree_twistComplex` — the termwise twist of a locally
  bounded complex of finite locally free modules is one again.
* `Stacks.Chow.isFiniteLocallyFreeOfRank_restrict_tensor` — on an open where `M` is finite
  locally free of rank `r`, so is `M ⊗ ℒ`.
* `Stacks.Chow.hasDefinedChernClasses_derivedTwist` — if the Chern classes of `E` are defined,
  so are those of `E ⊗ ℒ`.
* `Stacks.Chow.isPerfect_derivedTwist` — if `E` is perfect, so is `E ⊗ ℒ`.

## Implementation notes

The derived tensor product is `Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor`,
the one Stacks 079U (`Stacks.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`) is
stated for, and the termwise tensor product is its underlying
`Stacks.SheafOfModules.Tensor.sheafTensor`, so that the comparison of the derived tensor
product with a K-flat right factor applies without transport.

## References

* [Stacks Project, Tag 0FAF](https://stacks.math.columbia.edu/tag/0FAF)
* [Stacks Project, Tag 0F9E](https://stacks.math.columbia.edu/tag/0F9E)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 09J5](https://stacks.math.columbia.edu/tag/09J5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.DerivedTensor.RingedSite (derivedTensorProductFunctor canonicalDerivedTensorProduct)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace Stacks.Chow

-- The standard model of the derived category is the one `Stacks.Chow.EnvelopePresentation` and
-- the derived pullback are stated at; the priority beats the locally small model, which is a
-- global instance.
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing StacksDraft.KFlat.modulePullback

/-! ### The twist of an object and of a complex -/

section Twist

variable {X : Scheme.{u}}

end Twist

/-! ### Invertible modules are flat and of rank one -/

section Invertible

variable {X : Scheme.{u}}

/-- **An invertible module on a scheme is flat**: its stalks are invertible modules over the
local rings, hence flat. -/
theorem isFlat_of_isInvertible (L : X.Modules)
    [h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L :=
  Stacks.SheafOfModules.isFlat_of_isInvertible (X := X.toRingedSpace) L
    (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h)

end Invertible

/-! ### Tensor products of finite locally free modules -/

section TensorRank

variable {X : Scheme.{u}}

end TensorRank

/-! ### The derived twist of a complex and of a derived pullback -/

section Derived

variable {X : Scheme.{u}}

end Derived

/-! ### Twisting preserves the condition of Stacks 0F9E (1) -/

section Envelope

variable {X : Scheme.{u}}

end Envelope

/-! ### Twisting preserves perfectness -/

section Perfect

variable {X : Scheme.{u}}

end Perfect

end Stacks.Chow

end
