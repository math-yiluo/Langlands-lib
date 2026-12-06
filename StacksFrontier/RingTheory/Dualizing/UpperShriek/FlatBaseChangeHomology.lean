module

public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Tactic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import StacksCore.RingTheory.Nakayama
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.Algebra.Homology.Resolution.Existence
public import StacksFrontier.Algebra.Homology.SpectralSequence.HomologicalFiltration
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.DerivedFunctor
public import StacksFrontier.CategoryTheory.Adjunction.Mates
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.DoubleResolution
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.MilnorShortExact
public import StacksFrontier.Homology.Devissage.DerivedHomCoproductsLargeUniverse
public import StacksFrontier.Homology.KFlat.Iso
public import StacksFrontier.Homology.Perfect.Lifting
public import StacksFrontier.Homology.TensorComplex.SingleTensor
public import StacksFrontier.Homology.TorAmplitude.CanonicalCertificate
public import StacksFrontier.RingTheory.AdicCompletion.Basic
public import StacksFrontier.RingTheory.AdicCompletion.EvalFactorPow
public import StacksFrontier.RingTheory.Dualizing.Complexes.Uniqueness
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.Defs
public import StacksFrontier.RingTheory.Dualizing.UpperShriek.RingEquivIso
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Koszul.Augmentation
public import StacksFrontier.RingTheory.Koszul.Homotopy
public import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective
public import StacksFrontier.RingTheory.Module.Projective.Lifting
public import StacksFrontier.RingTheory.Spectrum.Prime.DimensionTwoOpens
public import StacksFrontier.RingTheory.Tor.Balancing.Naturality
public import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# A cohomological criterion for morphisms out of a flat base change

Let `g : R → S` be a flat homomorphism of commutative rings, `X` an object of `D(R)` and `V` an
object of `D(S)`.  A morphism `f : X ⊗_R^L S ⟶ V` is determined by its transpose
`t : X ⟶ V|_R`, and on cohomology `H^n(f)` is the `S`-linear extension of `H^n(t)`: the
cohomology of `X ⊗_R^L S` is `H^n(X) ⊗_R S`.  Consequently two such morphisms `f₁, f₂` whose
transposes differ by an automorphism `θ` of `V|_R`, `t₁ = t₂ ≫ θ`, have the same invertibility as
soon as `θ` commutes with multiplication by every element of `S`: on cohomology `θ` is then an
`S`-linear automorphism, even though `θ` itself need not be the restriction of a morphism of
`D(S)`.

## Main results

* `Dualizing.FlatHomology.homology_map_adj_counit` — the counit of the derived
  extension–restriction adjunction along a flat map induces, on cohomology, the counit of the
  module adjunction.
* `Dualizing.FlatHomology.isIso_of_homEquiv_eq_comp` — the cohomological criterion.
* `Dualizing.FlatHomology.derivedHom_map_smul_id` and
  `Dualizing.FlatHomology.restrictScalars_mapDerivedCategory_map_smul_id` — derived
  coextension and derived restriction of scalars along `f` carry multiplication by `a` to
  multiplication by `f a`, and multiplication by `f a` to multiplication by `a`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing.FlatHomology

noncomputable section

section ShortComplex

variable {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)

end ShortComplex

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

section Core

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end Core

section Linear

section ScalarAction

universe uA uB

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B] (f : A →+* B)

end ScalarAction

end Linear

section Flat

variable {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)

/-- Extension of scalars along `g`. -/
abbrev E : ModuleCat.{max v u} R ⥤ ModuleCat.{max v u} S :=
  ModuleCat.extendScalars.{u, u, max v u} g

/-- Extension of scalars is a left adjoint. -/
instance : (E.{u, v} g).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} g).isLeftAdjoint

/-- Extension of scalars is additive. -/
instance : (E.{u, v} g).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{max v u, u, u} g).left_adjoint_additive

variable [PreservesFiniteLimits (E.{u, v} g)]

end Flat

end

end Dualizing.FlatHomology
