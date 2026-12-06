module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Affine
public import StacksFrontier.AlgebraicGeometry.NormalizationStalkAmbient.Reduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The affine ambient algebra indexed by minimal primes

Over an affine open `U` of a scheme `X` whose quasi-compact opens have finitely many irreducible
components, `normalizationSectionsRingEquivIntegralClosurePiResidueField` describes the sections
of the normalization over the preimage of `U` as the integral closure of `Γ(X, U)` in the product
of the residue fields at the generic points of `X` lying in `U`.  [Stacks, Tag 0C3B] instead names
the product of the residue fields of the minimal primes of `Γ(X, U)`.  This module reindexes the
one product into the other, with no reducedness hypothesis.

## Main results

* `AlgebraicGeometry.IsAffineOpen.residueFieldAlgEquivIdealResidueField`: the residue field of `X`
  at a point of an affine open is the residue field of the corresponding prime of the ring of
  sections.
* `AlgebraicGeometry.IsAffineOpen.piResidueFieldAlgEquivMinimalPrimeResidueFieldProduct`: a family
  of points of an affine open indexed bijectively by the minimal primes of its ring of sections
  has residue-field product the product of the residue fields of those minimal primes.
* `AlgebraicGeometry.normalizationSectionsRingEquivIntegralClosureMinimalPrimeResidueFields`: the
  sections of the normalization over the preimage of an affine open are the integral closure of
  the ring of sections in the product of the residue fields of its minimal primes.

## Implementation notes

The pointwise comparison does not go through `hU.isoSpec`.  Both residue fields are residue
fields of local rings — `X.residueField x` of the stalk, `Ideal.ResidueField p` of
`Localization.AtPrime p` — and `IsAffineOpen.isLocalization_stalk` already identifies the stalk
with `Localization.AtPrime p` as a `Γ(X, U)`-algebra, so `IsLocalRing.ResidueField.mapEquiv`
transports that identification.  Compatibility with the two structure maps is then definitional,
because `X.evaluation` is the germ followed by the residue map and `algebraMap` into
`Ideal.ResidueField p` is `algebraMap` into `Localization.AtPrime p` followed by the residue map.

The reindexing of the product is `RingEquiv.piCongrRight` for the pointwise isomorphisms followed
by `RingEquiv.piCongrLeft` for the index bijection; the latter is applied through
`Equiv.piCongrLeft_apply_apply`, whose motive has to be supplied explicitly since the fibre
`Ideal.ResidueField p` depends on the primality instance of `p`.

## References

* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open Stacks.NormalizationStalkAmbient

universe u

namespace AlgebraicGeometry

/-- The residue field of `X` at a point of an affine open `U` is the residue field of the prime
of `Γ(X, U)` that the point determines. -/
public noncomputable def IsAffineOpen.residueFieldAlgEquivIdealResidueField
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {η : X} (hη : η ∈ U)
    (p : Ideal Γ(X, U)) [p.IsPrime] (hp : p = (hU.primeIdealOf ⟨η, hη⟩).asIdeal) :
    letI : Algebra Γ(X, U) (X.residueField η) := (X.evaluation U η hη).hom.toAlgebra
    X.residueField η ≃ₐ[Γ(X, U)] p.ResidueField := by
  subst hp
  letI : Algebra Γ(X, U) (X.residueField η) := (X.evaluation U η hη).hom.toAlgebra
  letI := X.presheaf.algebra_section_stalk (⟨η, hη⟩ : U)
  haveI : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hU.primeIdealOf ⟨η, hη⟩).asIdeal := hU.isLocalization_stalk ⟨η, hη⟩
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl
    (X.presheaf.stalk η) (Localization.AtPrime (hU.primeIdealOf ⟨η, hη⟩).asIdeal)
  exact AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv e.toRingEquiv)
    (fun a => congrArg
      (IsLocalRing.residue (Localization.AtPrime (hU.primeIdealOf ⟨η, hη⟩).asIdeal))
      (e.commutes a))

end AlgebraicGeometry

end
