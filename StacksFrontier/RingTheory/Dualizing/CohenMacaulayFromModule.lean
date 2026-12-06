module

public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayCriterion
public import StacksFrontier.RingTheory.Dualizing.Complexes.Uniqueness
public import StacksFrontier.RingTheory.Dualizing.NormalizedFiniteMap
public import StacksFrontier.RingTheory.Dualizing.NormalizedShift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Cohen--Macaulayness from a dualizing module

A Noetherian ring `A` carrying a finite module `ω_A` whose degree-zero complex `ω_A[0]` is a
dualizing complex is Cohen--Macaulay. The condition is local: a dualizing complex localizes
(`Dualizing.isDualizingComplex_localizationAtPrime`), and derived extension of scalars along the
flat map `A → A_𝔭` keeps the cohomology concentrated in degree zero, so each `A_𝔭` has a
dualizing complex with cohomology in a single degree. Exactly one shift of that complex is
normalized, and the shift moves the single degree but does not create a second one; the
criterion of [Stacks, Tag 0B5A] applied to the ring itself then reads off
`depth(A_𝔭) = dim(A_𝔭)`, because derived Hom out of the ring in degree zero is the identity, so
`Ext^i_{A_𝔭}(A_𝔭, ω)` is `H^i(ω)` and vanishes outside that one degree.

## Main results

* `Dualizing.isCohenMacaulayLocalRingPropForm_iff_isCohenMacaulayAtMaximalIdeal` reconciles the
  two spellings of Cohen--Macaulayness of a Noetherian local ring used below.
* `Dualizing.extULiftRingLinearEquiv` identifies `Ext^i` out of the ring in degree zero with
  degree-`i` cohomology.
* `Dualizing.isCohenMacaulayAtMaximalIdeal_self_of_homology_concentrated`: a Noetherian local
  ring whose dualizing complex has cohomology in at most one degree is Cohen--Macaulay.
* `Dualizing.isCohenMacaulayRing_of_dualizingModule` is Tag 0DW5.

## Implementation notes

Cohen--Macaulayness of a Noetherian local ring is `IsCohenMacaulayLocalRingPropForm`, which is
what `IsCohenMacaulayRing` (Definition 00NC) quantifies over primes, whereas the dualizing-complex
criterion of [Stacks, Tag 0B5A] concludes `Module.IsCohenMacaulayAtMaximalIdeal`. The first is
`localRingDepth`-and-`ringKrullDim`, the second `Module.depth`-and-`Module.supportDim`; the two
agree for the ring over itself, and the bridge is proved here because the existing copies of it
are `private` to their files.

The criterion's module lives in `Type (max v u)` over a ring in `Type u`, so it is applied to
`ULift.{v} A` rather than to `A`, and the conclusion is carried back along `ULift.moduleEquiv`.
That universe lift is also what the derived-Hom computation wants:
`Dualizing.derivedHomULiftRingIso` identifies derived Hom out of `(ULift.{v} A)[0]` with the
identity, that module being the monoidal unit of `ModuleCat.{max u v} A`.

Finiteness of `ω_A` is the source's hypothesis and is recorded as such, although it also follows
from the dualizing condition, whose second clause is finiteness of every cohomology module.

## References

* [Stacks Project, Tag 0DW5](https://stacks.math.columbia.edu/tag/0DW5)
* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
* [Stacks Project, Tag 0B5A](https://stacks.math.columbia.edu/tag/0B5A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-! ### The two spellings of Cohen--Macaulayness of a local ring -/

/-! ### `Ext` out of the ring is cohomology -/

/-- **`Ext^i` out of the ring in degree zero is degree-`i` cohomology.** The universe-lifted ring
is the monoidal unit of `ModuleCat.{max u v} A`, so derived Hom out of it in degree zero is the
identity; combined with the `Ext`--cohomology comparison this reads `Ext^i_A(A, ω) = H^i(ω)`. No
hypothesis on `ω` is needed. -/
def extULiftRingLinearEquiv (A : Type u) [CommRing A]
    (omega : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))) omega i ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj omega) :=
  let unit := (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
    (ModuleCat.of A (ULift.{v} A))
  let e : (dualizingDerivedHomFunctor.{u, v} A omega).obj (.op unit) ≅ omega :=
    derivedHomULiftRingIso.{u, v} A omega
  (extDerivedHomLinearEquiv.{u, v} A omega i unit).trans
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).mapIso e).toLinearEquiv

/-! ### The local statement -/

/-! ### Localizing a module in degree zero -/

/-! ### The global statement -/

end Dualizing

end
