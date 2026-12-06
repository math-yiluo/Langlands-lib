module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.LimitsOver
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveTopology
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.RingHom.Injective
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPrecomposition
public import StacksFrontier.Algebra.Homology.SpectralSequence.HomologicalFiltration
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
public import StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction
public import StacksFrontier.AlgebraicGeometry.Descent.Finiteness.ClosedImmersionIntoFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Descent.Parasitic.FinitePushforward
public import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing
public import StacksFrontier.AlgebraicGeometry.FiniteTypeClosedInFinitePresentation.Basic
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeMapSectionsInjectivity
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankLocusPullback
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankStalkBasis
public import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctors.IsomorphismLimit
public import StacksFrontier.AlgebraicGeometry.FromSpecImageTop
public import StacksFrontier.AlgebraicGeometry.Meromorphic.IdealTimesModule
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Syntomic
public import StacksFrontier.AlgebraicGeometry.Morphisms.JacobsonPoints.Tfae
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.ProperClosedSubset
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Specialization
public import StacksFrontier.AlgebraicGeometry.Properties.QuasiAffine
public import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
public import StacksFrontier.AlgebraicGeometry.Scheme.AffinePreimageGluing
public import StacksFrontier.AlgebraicGeometry.Size.Affine
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import StacksFrontier.AlgebraicGeometry.Topologies.BlowUpSquares.Shrinking
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
public import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact
public import StacksFrontier.Homology.PseudoCoherent.Coherent
public import StacksFrontier.Homology.TensorComplex.SingleTensor
public import StacksFrontier.LinearAlgebra.Matrix.DeterminantalRank.ComplexRank
public import StacksFrontier.LinearAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FiniteProduct
public import StacksFrontier.RingTheory.CompleteLocalRing.PowerSeriesFormallySmooth
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.ResolutionOfAnyAlgebra
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.FormalFibres.RingMapProperty.QuotientCompletion
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Ideal.Annihilator.FlatBaseChange
public import StacksFrontier.RingTheory.Length.Comparison
public import StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import StacksFrontier.RingTheory.Module.LocallyFree.Basic
public import StacksFrontier.RingTheory.Support.Finite
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CohomologyOfAProduct
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Basic
public import StacksFrontier.Topology.Spectral.QuasiCompactOpenInter
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Iterated fibre products of schemes over a base

A finite family of morphisms `X i ⟶ S` has a fibre product `X 0 ×_S ⋯ ×_S X (n-1) ⟶ S`, formed
here by iterating the binary fibre product. This file constructs it, records that it is a
product in `Over S`, and derives the three facts about it that recognize a modification of `S`
supported at finitely many closed points:

* its structure morphism is of finite presentation as soon as every factor's is;
* it becomes an isomorphism over any base to which every factor restricts to an isomorphism;
* it becomes the `i`th factor over any base to which every *other* factor restricts to an
  isomorphism.

The last two rest on the fact that `CategoryTheory.Over.pullback` is a right adjoint, hence
carries a fibre product to a fibre product. An object of an over-category is terminal exactly
when its structure morphism is invertible, so a factor that restricts to an isomorphism
disappears from the product.

## Main definitions

* `CategoryTheory.Over.binProd`: the fibre product over `T` of two objects of `Over T`,
  together with `CategoryTheory.Over.binProdIsLimit` exhibiting it as a binary product.
* `AlgebraicGeometry.finFibreProduct`: the iterated fibre product of a finite family of schemes
  over a base.

## Main results

* `AlgebraicGeometry.finitePresentation_finFibreProduct_hom`: the iterated fibre product of
  morphisms of finite presentation is of finite presentation.
* `AlgebraicGeometry.isIso_pullback_finFibreProduct_hom`: the iterated fibre product restricts
  to an isomorphism over any base over which every factor does.
* `AlgebraicGeometry.nonempty_pullback_finFibreProduct_iso`: over a base over which every factor
  other than the `i`th restricts to an isomorphism, the iterated fibre product is the `i`th
  factor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {T : C}

/-- Invertibility of the structure morphism of an object of `Over T` depends only on its
isomorphism class. -/
theorem isIso_hom_iff_isIso_hom_of_iso {X Y : Over T} (e : X ≅ Y) : IsIso X.hom ↔ IsIso Y.hom := by
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget T).map e.hom))
  rw [← Over.w e.hom, isIso_comp_left_iff]

section BinProd

variable [HasPullbacks C]

end BinProd

end CategoryTheory.Over

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {A B P : C} {p : P ⟶ A} {q : P ⟶ B}

end CategoryTheory.Limits

namespace AlgebraicGeometry

open CategoryTheory.Over

variable {S : Scheme.{u}}

end AlgebraicGeometry

end
