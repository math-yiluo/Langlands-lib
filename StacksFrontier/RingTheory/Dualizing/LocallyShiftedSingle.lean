module

public import Mathlib.Algebra.Module.FinitePresentation
public import StacksFrontier.Homology.PseudoCoherent.Coherent
public import StacksFrontier.Homology.Tor.BaseChangeTensorIso
public import StacksFrontier.Homology.TorAmplitude.DerivedComparison
public import StacksFrontier.RingTheory.Dualizing.Complexes.Uniqueness
public import StacksFrontier.RingTheory.Dualizing.FlatLocalGorenstein
public import StacksFrontier.RingTheory.Dualizing.LocalizationAwayDualizing
public import StacksFrontier.RingTheory.Dualizing.NormalizedShift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Local trivialization of a dualizing complex

A dualizing complex on a Noetherian ring is, near a prime whose local ring is Gorenstein, a
shifted copy of the structure sheaf: there is an element `f` outside the prime and an integer `n`
such that the derived localization of the complex away from `f` is the free module of rank one
placed in degree `-n`.

## Main results

* `Dualizing.IsDualizingComplex.exists_isLocalized_iso_shift_single`: the local trivialization.

## Implementation notes

The argument first works over the local ring. There the local criterion
`Dualizing.isGorensteinLocalRing_iff_isInvertible_localization` makes the localized complex
invertible, hence locally a shifted unit; since the ring is local the covering element is a unit,
so the shift already holds over the local ring itself. That pins the cohomology of the localized
complex to a single degree `n`, where it is free of rank one. Both pieces of data are then spread
out: the cohomology modules are finite, so the degree-`n` trivialization lifts to an `A`-linear map
that becomes bijective away from one element, and each of the finitely many other cohomology
modules, which vanish at the prime, vanishes away from another. The product of those elements is
the `f` of the statement.

The restriction to the principal open `D(f)` is the canonical derived extension of scalars to
`Localization.Away f`, whose input module universe is independent of the ring universe.

## References

* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Cohomology commutes with derived localization at a prime: the localization of `H^n` is the
`n`-th cohomology of the derived localization. -/
private noncomputable def localizedHomologyAtPrimeIsoGeneric
    {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{v} A)) (n : ℤ) :
    ModuleCat.of A (LocalizedModule p.primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K)) ≅
      (ModuleCat.restrictScalars (algebraMap A (Localization.AtPrime p))).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat.{max u v} (Localization.AtPrime p)) n).obj
          ((StacksDraft.PseudoCoherence.derivedExtensionScalars
            (algebraMap A (Localization.AtPrime p))).obj K)) := by
  let B := Localization.AtPrime p
  let U := ModuleCat.uliftFunctor.{u, v} A
  let Kbig := U.mapDerivedCategory.obj K
  let eHom := (StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso U n).app K
  let eLoc := (CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso
    (R := A) (A := B) p.primeCompl n).app Kbig
  let eLift := (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, max v u}
    p.primeCompl).mapIso eHom
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{v} A) n).obj K
  let eULift := localizedModuleUliftIso (R := A) p.primeCompl (M := H)
  have e : (ModuleCat.restrictScalars (algebraMap A B)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} B) n).obj
        ((StacksDraft.PseudoCoherence.derivedExtensionScalars
          (algebraMap A B)).obj K)) ≅
        ModuleCat.of A (LocalizedModule p.primeCompl H) := by
    change (ModuleCat.restrictScalars (algebraMap A B)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} B) n).obj
          ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars
            (algebraMap A B)).functor.obj Kbig)) ≅ _
    exact eLoc ≪≫ eLift ≪≫ eULift
  exact e.symm

end Dualizing
