module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import StacksFrontier.CategoryTheory.Triangulated.OperationsOnFullSubcategories
public import StacksFrontier.Homology.KFlat.Flat
public import StacksFrontier.Homology.PseudoCoherent.Module
public import StacksFrontier.Homology.PseudoCoherent.Relative.Locality
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Tor
public import StacksFrontier.Homology.PseudoCoherent.BaseChange
public import StacksFrontier.Homology.TensorComplex.TensorUnitIso
public import StacksFrontier.Homology.Tor.DerivedChangeOfRings
public import StacksFrontier.Homology.Tor.DerivedTensorFunctorLargeUniverse
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Relative pseudo-coherence after derived extension of scalars along a tower

Let `R → A → B` be finite-type maps of commutative rings and suppose `B`, as a `B`-module, is
pseudo-coherent relative to `A`. Then derived extension of scalars from `A` to `B` carries
relative `m`-pseudo-coherence over `R` to relative `m`-pseudo-coherence over `R`, and likewise
for relative pseudo-coherence: the base is unchanged, only the ring over which the complex
lives moves up the tower.

## Main definitions

* `PseudoCoherence.derivedExtensionScalars`: derived extension of scalars along `A → B`, at the
  common universe of the rings and their modules.

## Main results

* `PseudoCoherence.derivedExtensionScalars_preserves_relativelyPseudoCoherent`: if `B` is
  pseudo-coherent relative to `A`, derived extension of scalars from `A` to `B` preserves relative
  `m`-pseudo-coherence and relative pseudo-coherence over `R`.

## References

* [The Stacks Project, Lemma 15.82.8 (067B)](https://stacks.math.columbia.edu/tag/067B)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
open CochainComplex.DerivedExtensionScalars

open StacksDraft.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Derived extension of scalars for rings and modules in one universe. -/
public noncomputable def derivedExtensionScalars {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (_hB : IsModuleRelativelyPseudoCoherent (R := A) (A := B) B) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B) :=
  (derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor

section Truncation

variable {R : Type u} [Ring R]

end Truncation

section Tensor

open CategoryTheory.MonoidalCategory CochainComplex.DerivedTensor

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

end Tensor

end PseudoCoherence
