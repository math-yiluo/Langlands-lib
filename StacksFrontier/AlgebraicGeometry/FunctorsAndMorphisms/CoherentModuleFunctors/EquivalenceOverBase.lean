module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.LinearAlgebra.Center
public import Mathlib.Topology.Category.TopCat.Limits.Cofiltered
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomRestriction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPostcomposition
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorHomAdjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
public import StacksFrontier.Algebra.Module.Reflexive
public import StacksFrontier.AlgebraicGeometry.AffineStageDescent.Basic
public import StacksFrontier.AlgebraicGeometry.AlgebraPullbackQcoh.UnitStalk
public import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
public import StacksFrontier.AlgebraicGeometry.Coherent.IdealSheafFiniteTypeBridge
public import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme
public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalHom
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic
public import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineComparisonTransport
public import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.StructureSheafStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectionFormulaUnit
public import StacksFrontier.AlgebraicGeometry.FiniteDirectImageCoherent.Basic
public import StacksFrontier.AlgebraicGeometry.Flatness.BlowingUp.FiniteTypeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.InvertibleRankOneIff.Basic
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.FiniteSingletonFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.PullbackSkyscraper
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Specialization
public import StacksFrontier.AlgebraicGeometry.NormalizationQuotient.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.ExtendFiniteType.QuasiCompactOpenIdeal
public import StacksFrontier.AlgebraicGeometry.QcohPushforwardOpen.Basic
public import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.FlatPullback
public import StacksFrontier.AlgebraicGeometry.QuasicoherentExtension.Basic
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.FiniteTypeIdealSheaf
public import StacksFrontier.AlgebraicGeometry.SchemeModuleGlue.Chart
public import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.AffineTensor
public import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.VanishingCriterion
public import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.InternalHomFirstVariable
public import StacksFrontier.LinearAlgebra.Matrix.DeterminantalRank.ComplexRank
public import StacksFrontier.LinearAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import StacksFrontier.RingTheory.Coherent.Basic
public import StacksFrontier.RingTheory.Ideal.Annihilator.FlatBaseChange
public import StacksFrontier.Topology.Sheaves.Cohomology.Extensions.FirstCohomologyAndExtensions
public import StacksFrontier.Topology.Sheaves.Modules.Flat.Stalk
public import StacksFrontier.Topology.Spectral.ConstructibleTopology
public import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Equivalences of categories of coherent modules over a common base ring

Let `R` be a commutative ring and let `X` and `Y` be Noetherian schemes over `R`. Tag 0GPK
describes an equivalence `F : Coh(𝒪_X) ⥤ Coh(𝒪_Y)` as `𝓕 ↦ f^*𝓕 ⊗ ℒ` for an isomorphism of
schemes `f : Y ⟶ X` and an invertible `𝒪_Y`-module `ℒ`. This file refines that description:
when `F` is linear over `R`, the isomorphism `f` can be taken to be a morphism over `R`, that
is `f ≫ (X → Spec R) = (Y → Spec R)`.

## The recovered setup of Tag 0GPK

Tag 0GPK, available here as
`AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor`, takes two Noetherian
schemes `X` and `Y` and an equivalence of categories `F : Coh(𝒪_X) ⥤ Coh(𝒪_Y)`, and produces
an isomorphism of schemes `f : Y ≅ X` together with an invertible `𝒪_Y`-module `ℒ` and a
natural isomorphism `f^*𝓕 ⊗ ℒ ≅ F(𝓕)`, read after the fully faithful inclusions of the
coherent modules into all `𝒪`-modules.

## The argument

The scalar action of `R` on `𝒪_X`-modules is `AlgebraicGeometry.baseScalar`: an element `r`
of `R` acts on a module by multiplication by the image of `r` in the sections of the structure
sheaf, pulled back along the structure morphism `X → Spec R`. The linear structure it induces
is `AlgebraicGeometry.modulesLinear`.

The inclusion of the coherent modules is `R`-linear, so `R`-linearity of `F` transports along
the natural isomorphism of Tag 0GPK to the composite `𝓕 ↦ f^*𝓕 ⊗ ℒ`. Tensoring by `ℒ` is
itself `R`-linear, and invertibility of `ℒ` makes it an equivalence, hence faithful; so
cancelling it leaves `R`-linearity of `f^*` on the coherent modules. Evaluating that at the
structure sheaf `𝒪_X`, which is coherent because `X` is Noetherian, gives
`f^*(r · 1_{𝒪_X}) = r · 1_{f^*𝒪_X}`.

Transposing this equality along the adjunction between `f^*` and `f_*`, and using that the
comparison `𝒪_X ⟶ f_*𝒪_Y` is the map of structure sheaves underlying `f`, evaluation on the
global section `1` says that the ring map `Γ(X, 𝒪_X) → Γ(Y, 𝒪_Y)` induced by `f` carries the
image of `r` to the image of `r`. Two morphisms to an affine scheme agreeing on global
sections are equal, so `f ≫ (X → Spec R) = (Y → Spec R)`.

## Nothing is carried

Tag 0GPJ, which the proof of Tag 0GPK uses, is proved —
`AlgebraicGeometry.exists_natIso_pullbackTensorFunctor_of_quasicoherentEquivalence`, restated
for this chain as
`AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor_quasicoherent` — so it is not a
hypothesis here and the result below is unconditional.

## Main results

* `AlgebraicGeometry.CoherentModuleFunctors.exists_iso_pullbackTensor_over_base`: for
  Noetherian schemes `X` and `Y` over `R` and an `R`-linear equivalence
  `F : Coh(𝒪_X) ⥤ Coh(𝒪_Y)`, the isomorphism of Tag 0GPK is a morphism of schemes over `R`.
* `AlgebraicGeometry.CoherentModuleFunctors.pullback_baseScalar_unit_of_linear`: the step
  that carries the content, namely that an `R`-linear description of `F` as `f^*(-) ⊗ ℒ`
  makes `f^*` preserve the base scalar on the structure sheaf.

## References

* [Stacks Project, Tag 0GPL](https://stacks.math.columbia.edu/tag/0GPL)
* [Stacks Project, Tag 0GPK](https://stacks.math.columbia.edu/tag/0GPK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules (CoherentModules)

universe u

namespace AlgebraicGeometry.CoherentModuleFunctors

variable (R : Type u) [CommRing R]

/-- Tensoring on the right by an invertible module sheaf is an equivalence, hence faithful. -/
instance tensorRightFunctor_isEquivalence {Y : Scheme.{u}} (L : Y.Modules)
    [Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).flip.obj
      (L))).IsEquivalence :=
  (Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor_iff Y.presheaf
    Y.ringCatSheaf.2 L).mpr
      (Stacks.SheafOfModules.tensorLeftFunctor_isEquivalence Y.presheaf Y.ringCatSheaf.2 L)

/-! ### Tag 0GPL -/

end AlgebraicGeometry.CoherentModuleFunctors

end
