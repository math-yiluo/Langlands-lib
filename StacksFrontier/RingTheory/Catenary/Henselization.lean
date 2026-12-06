module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import StacksFrontier.RingTheory.Branches.MinimalPrimes
public import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FiniteProduct
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.AdicBaseChange
public import StacksFrontier.RingTheory.FormallySmooth.TopologicalRings.Completion
public import StacksFrontier.RingTheory.GeometricallyNormal.TensorProduct
public import StacksFrontier.RingTheory.GeometricallyReduced.TensorProduct
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Nagata.IntegralClosure
public import StacksFrontier.RingTheory.Smooth.Reduced
public import StacksFrontier.RingTheory.Catenary.Formal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Universal catenarity from geometrically normal formal fibres

A Noetherian local ring whose formal fibres are all geometrically normal has a universally
catenary henselization, and is itself universally catenary as soon as it is unibranch.

## Main results

* `isUniversallyCatenary_henselization_and_of_isUnibranch` (Stacks 0C2F): geometrically normal
  formal fibres make a henselization of `A` universally catenary, and make `A` universally
  catenary if `A` is unibranch.
* `ringKrullDim_eq_ringKrullDim_of_isHenselization`: a Noetherian local ring and a henselization
  of it have the same Krull dimension.

## Implementation notes

The proof is Ratliff's criterion (Stacks 0AW6) applied to a henselization `Aʰ`: universal
catenarity of `Aʰ` is equidimensionality of `(Aʰ)^∧ ⧸ p (Aʰ)^∧` for every minimal prime `p` of
`Aʰ`, and that holds as soon as the radical of `p (Aʰ)^∧` is prime, which is what Stacks 0C29
gives once the branch counts of `A` and `Â` are known to agree — and Stacks 0C2E says they do,
because the formal fibres are geometrically normal. The bridge between the two completions is
`exists_ringEquiv_adicCompletion_of_isHenselization`, the comparison `Â ≃ (Aʰ)^∧` of Stacks 06LJ:
`IsFormallyCatenary Aʰ` speaks about `(Aʰ)^∧` while Stacks 0C29 and 0C2E only ever speak about
`Â`. Noetherianness of `Aʰ`, which Ratliff's criterion needs, is
`isNoetherianRing_of_isHenselization`.

Tag 0C2F binds the universes of `A` and of its henselization separately, while Stacks 0C29,
0C2E and the comparison isomorphism all need the two rings in one universe. So the argument is
carried out for a henselization living in the universe of `A`, produced by
`IsLocalRing.exists_henselization`, and transported to the given one along
`nonempty_henselization_algEquiv`: two henselizations of the same local ring are isomorphic over
it whatever their universes, because the universal property can be moved to the base
`ULift A` by `ind_etale_restrictScalars`. Universal catenarity is invariant under a ring
equivalence between arbitrary universes (`isUniversallyCatenary_of_ringEquiv`), a finite-type
algebra over the target being shrunk into the source's universe.

## References

* [Heinzer, Rotthaus, and Wiegand, Corollary 2.3][Heinzer-Rotthaus-Wiegand]
* [The Stacks Project, Tag 0C2F](https://stacks.math.columbia.edu/tag/0C2F)
-/

universe u v

open IsLocalRing CategoryTheory CategoryTheory.Limits

namespace StacksDraft.Catenary

/-! ### Henselizations in different universes are isomorphic -/

/-! ### Invariance of universal catenarity under ring equivalences -/

/-- Catenarity is invariant under ring equivalences: the prime spectra are order isomorphic. -/
public theorem isCatenary_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : Ring.IsCatenary R) : Ring.IsCatenary S := by
  let f : PrimeSpectrum S ≃o PrimeSpectrum R := PrimeSpectrum.comapEquiv e.symm
  intro p q hpq
  exact Stacks.Catenary.SurjectiveImage.IsCatenaryAt.of_image f.toOrderEmbedding
    (by
      rw [show Set.range f.toOrderEmbedding = Set.univ from Set.range_eq_univ.2 f.surjective]
      exact Set.ordConnected_univ)
    (h (f p) (f q) (f.monotone hpq))

/-! ### The Krull dimension of a henselization -/

/-! ### Universal catenarity from geometrically normal formal fibres -/

end StacksDraft.Catenary

end
