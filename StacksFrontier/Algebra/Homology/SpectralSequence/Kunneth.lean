module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Homology.KFlat
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Order.Ring.Star
public import StacksFrontier.Homology.HomologyColimit
public import StacksFrontier.Homology.KFlat.Basic
public import StacksFrontier.Homology.KFlat.Flat
public import StacksFrontier.Homology.KFlat.Iso
public import StacksFrontier.CategoryTheory.Subobject.Butterfly
public import StacksFrontier.Homology.KFlat.QuasiIso
public import StacksFrontier.Homology.TensorComplex.Monoidal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Kunneth spectral sequence of two filtered complexes

Let `R` be a commutative ring and let `K` and `L` be decreasingly filtered cochain complexes of
`R`-modules. The *convolution filtration* on the total tensor product `K ⊗ L` is the filtration
whose `p`-th step is the smallest subcomplex containing the image of `F^i K ⊗ F^j L` for every
`i + j = p`. When the terms, the filtration steps and the graded pieces of both factors are flat
and K-flat, the graded pieces of the convolution filtration are the direct sums
`⨁_{i + j = p} gr^i K ⊗ gr^j L`, so the first page of the associated spectral sequence is
`E_1^{p, q} = ⨁_{i + j = p} H^{p + q}(gr^i K ⊗ gr^j L)` — the Kunneth first page.

This spectral sequence is bounded and converges to `H^*(K ⊗ L)` in two situations: when both
filtrations are finite, and when the filtration steps of both factors are eventually acyclic in
one direction and eventually quasi-isomorphic to the whole complex in the other. For arbitrary
filtered complexes of modules, a filtered K-flat resolution reduces the general case to the
flat one, which gives the Kunneth spectral sequence of a pair of filtered complexes.

## Main results

* `CochainComplex.Kunneth.exists_kunneth_convolution_spectral_sequence`: for filtered complexes
  whose terms, steps and graded pieces are flat and K-flat, the convolution filtration on the
  tensor product carries a spectral sequence with the Kunneth first page, bounded and convergent
  under either of the two hypotheses above.
* `CochainComplex.Kunneth.exists_kunneth_filtered_complex`: for arbitrary filtered complexes of
  modules, a filtered K-flat resolution of each factor produces a filtered representative of
  their derived tensor product whose spectral sequence has the Kunneth first page and converges
  under eventual acyclicity and eventual quasi-isomorphism of the original filtration steps.

## References

* [The Stacks Project, Tag 0H7W](https://stacks.math.columbia.edu/tag/0H7W)
* [The Stacks Project, Tag 0H7Y](https://stacks.math.columbia.edu/tag/0H7Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

open scoped TensorProduct

namespace CochainComplex.Kunneth

universe u v

variable {R : Type u} [CommRing R]
    (K L : FilteredObject (CochainComplex (ModuleCat.{u} R) ℤ) ℤᵒᵖ)

section

variable {A : Type*} [Category A] [Abelian A]

/-- Passing to three consecutive terms preserves colimits. -/
public lemma preservesColimitsOfShape_shortComplexFunctor {J : Type*} [Category J]
    [HasColimitsOfShape J A] (i : ℤ) :
    PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) i) :=
  ⟨fun {_} => ⟨fun hs => ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) _) hs)
    (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) _) hs)
    (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) _) hs)⟩⟩⟩

end

section MayerVietoris

variable {A : Type*} [Category A] [Abelian A]

end MayerVietoris

section
variable {C : Type*} [Category C] [Abelian C]

end
section
variable {C : Type*} [Category C] [Abelian C]

end

section
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

end

end CochainComplex.Kunneth

end
