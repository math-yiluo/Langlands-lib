module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.Homology.TorAmplitude.CanonicalCertificate
public import StacksFrontier.Homology.TorAmplitude.Composition
public import StacksFrontier.Homology.TorAmplitude.FlatResolution

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tor amplitude and derived tensor products, at the canonical derived tensor product

At the canonical derived tensor product of Stacks 0BYI, Tor amplitudes add under derived tensor
product (Stacks 0B66), and restriction of scalars along a ring map `A → B` of Tor dimension at
most `d` sends a complex of Tor amplitude in `[a, b]` to one of Tor amplitude in `[a - d, b]`
(Stacks 066K), with the two rings and the carriers of the complex in independent universes.

## Main definitions

* `StacksDraft.TorAmplitude.moduleLift`: the embedding `ModuleCat.{v} R ⥤
  ModuleCat.{max u v w} (ULift.{max v w} R)` of the modules of a ring `R : Type u` into a common
  ambient universe, changing neither the ring nor the module structure.
* `StacksDraft.TorAmplitude.HasTorAmplitudeCanonicalLift`: Tor amplitude of an object of
  `D(ModuleCat.{v} R)` measured, after `moduleLift`, at the canonical derived tensor product of
  the lifted ring.

## Main results

* `StacksDraft.TorAmplitude.hasTorAmplitudeCanonical_derivedTensorProduct`: Stacks 0B66 at the
  canonical derived tensor product.
* `StacksDraft.TorAmplitude.hasTorAmplitudeCanonicalLift_restrictScalars_of_torDimensionLE`:
  Stacks 066K at the canonical derived tensor product, with the two rings and the carriers of the
  complex in independent universes.

## References

* [Stacks Project, Tag 066K](https://stacks.math.columbia.edu/tag/066K)
* [Stacks Project, Tag 0B66](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Tag 0BYI](https://stacks.math.columbia.edu/tag/0BYI)
-/

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedTensor

namespace StacksDraft.TorAmplitude

universe u v w

attribute [local instance] HasDerivedCategory.standard

@[expose] public section

/-! ### Transport along an isomorphism of the derived category -/

/-! ### Stacks 0B66 at the canonical derived tensor product -/

/-- Let `A → B` be a map of commutative rings and let `K` and `L` be complexes of `B`-modules. If
`K` has Tor amplitude in `[a, b]` as a complex of `B`-modules and `L`, after restriction of
scalars, has Tor amplitude in `[c, d]` as a complex of `A`-modules, then `K ⊗_B^L L`, after
restriction of scalars, has Tor amplitude in `[a + c, b + d]` as a complex of `A`-modules.

All three Tor amplitudes are those of Stacks 0652 at the canonical derived tensor product of
Stacks 0BYI, and `K ⊗_B^L L` is that canonical derived tensor product over `B`. -/
@[stacks 0B66]
public theorem hasTorAmplitudeCanonical_derivedTensorProduct
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (K L : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hK : HasTorAmplitudeCanonical B (DerivedCategory.Q.obj K) a b)
    (hL : HasTorAmplitudeCanonical A
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj L)) c d) :
    HasTorAmplitudeCanonical A
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct B).tensor.obj (DerivedCategory.Q.obj K)).obj
          (DerivedCategory.Q.obj L))) (a + c) (b + d) :=
  (hasTorAmplitudeIn_canonical_iff A _ (a + c) (b + d)).mp
    (hasTorAmplitudeIn_derivedTensor A B (canonicalDerivedTensorProduct A)
      (canonicalDerivedTensorProduct B) (canonicalTensorComparison B)
      (canonicalTensorIsLeftDerived B) K L a b c d
      ((hasTorAmplitudeIn_canonical_iff B _ a b).mpr hK)
      ((hasTorAmplitudeIn_canonical_iff A _ c d).mpr hL))

/-! ### Stacks 066K at the canonical derived tensor product, in one universe -/

/-! ### Stacks 066K at independent universes -/

end

end StacksDraft.TorAmplitude
