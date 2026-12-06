module

public import StacksFrontier.Homology.PseudoCoherent.ChangeOfRings
public import StacksFrontier.Homology.PseudoCoherent.Relative.Composition
public import StacksFrontier.RingTheory.PseudoCoherentMap.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Relative pseudo-coherence over a pseudo-coherent ring map

Over a pseudo-coherent ring map `R → A`, the relative notions of Stacks 065I collapse onto the
absolute ones of Stacks 064Q: an object of `D(A)` is `m`-pseudo-coherent relative to `R` exactly
when it is `m`-pseudo-coherent, and relatively pseudo-coherent exactly when pseudo-coherent.

## Main results

* `PseudoCoherence.relativelyPseudoCoherent_iff_pseudoCoherent` (Stacks 0DHQ).

## Implementation notes

The two assertions the source separates by “respectively” are packaged as a conjunction. The
finite-type instance that the relative notions require is extracted from the pseudo-coherent
ring map hypothesis.

Taking `R → A → A` in Stacks 067D reduces the claim to the case `R = A`, where the empty
polynomial presentation `A[∅] ≅ A` is available: restriction of scalars along it changes nothing,
so Stacks 064Z and the presentation-independence of Stacks 065H identify relative
pseudo-coherence over `A` with pseudo-coherence over `A`.

## References

* [The Stacks Project, Lemma 15.83.11 (0DHQ)](https://stacks.math.columbia.edu/tag/0DHQ)
-/

open CategoryTheory
open StacksDraft.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

private lemma isPseudoCoherentFrom_iff_of_iso
    {S : Type u} [Ring S] {K L : DerivedCategory (ModuleCat.{u} S)} (e : K ≅ L) (m : ℤ) :
    IsPseudoCoherentFrom K m ↔ IsPseudoCoherentFrom L m :=
  ⟨fun h ↦ h.ofIso e, fun h ↦ h.ofIso e.symm⟩

/-- Relative `m`-pseudo-coherence over `R` is invariant under isomorphism in `D(A)`. -/
public lemma isRelativelyPseudoCoherentFrom_iff_of_iso
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L) (m : ℤ) :
    IsRelativelyPseudoCoherentFrom (R := R) K m ↔
      IsRelativelyPseudoCoherentFrom (R := R) L m :=
  forall_congr' fun _ ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    isPseudoCoherentFrom_iff_of_iso
      ((ModuleCat.restrictScalars.{u} f.toRingHom).mapDerivedCategory.mapIso e) m

end PseudoCoherence
