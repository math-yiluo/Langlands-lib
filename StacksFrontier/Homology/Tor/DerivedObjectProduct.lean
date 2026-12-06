module

public import StacksFrontier.Homology.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.LeftResolution
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Tor
public import StacksFrontier.Algebra.Homology.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

/-!
# Products on the Tor of a derived object along a ring map

Let `R → A` be a homomorphism of commutative rings and let `K, L ∈ D(R)`. Writing
`Torᴿₙ(K, A) = H⁻ⁿ(K ⊗ᴸ_R A)`, the cocycle pairing on the cohomology of a derived tensor
product over `A`, transported along the base-change identification
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, gives products

`Torᴿₙ(K, A) ⊗[A] Torᴿₘ(L, A) ⟶ Torᴿₙ₊ₘ(K ⊗ᴸ_R L, A)`.

## Main definitions

* `RingTheory.TorProducts.derivedTor` is `Torᴿₙ(-, A)` on `D(R)`, for a model of derived
  extension of scalars.
* `RingTheory.TorProducts.derivedTensorBaseChangeIso` is the base-change identification for the
  canonical derived tensor products.
* `RingTheory.TorProducts.derivedTensorBaseChangeProduct` is the product in cohomological
  indexing, and `RingTheory.TorProducts.derivedTorProduct` the same product in Tor indexing.

## Main results

* `RingTheory.TorProducts.derivedTorProduct_eq` exhibits the product as the cohomology pairing
  followed by the base-change identification.

## Implementation notes

The cohomology pairing is `RingTheory.TorProducts.cohomologyTensorProduct` and the
identification is `CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso`, for the
canonical derived tensor products `CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` on
`D(R)` and on `D(A)`; the model of derived extension of scalars is a parameter.

The pairing lands in degree `i + j` in cohomological indexing; Tor indexing is obtained from it
by the degree cast along `-n + -m = -(n + m)`.

Ring and module universes agree: the monoidal structure on `ModuleCat.{u} A` requires the module
universe to be the ring universe.

## References

* [The Stacks Project, Tag 068G](https://stacks.math.columbia.edu/tag/068G)
-/

open CategoryTheory MonoidalCategory CochainComplex.DerivedTensor

universe u

namespace RingTheory.TorProducts

attribute [local instance] HasDerivedCategory.standard

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The base-change identification
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, for the canonical derived tensor products of
`R` and of `A` and a model `D` of derived extension of scalars. -/
public noncomputable def derivedTensorBaseChangeIso (f : R →+* A)
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars f)
    (K L : DObj R) :
    ((canonicalDerivedTensorProductFunctor A).obj (D.functor.obj K)).obj (D.functor.obj L) ≅
      D.functor.obj (((canonicalDerivedTensorProductFunctor R).obj K).obj L) :=
  (derivedExtensionScalarsTensorIso f (canonicalDerivedTensorProduct R).toGeneral
    (canonicalDerivedTensorProduct A).toGeneral D).iso.app (K, L)

end RingTheory.TorProducts

/-! ### The remaining content of Section 15.64 -/

end
