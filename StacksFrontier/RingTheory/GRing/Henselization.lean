module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Descent
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Henselian.FiniteType.Basic.ProductOfLocalRings
public import StacksFrontier.RingTheory.Smooth.Normal
public import StacksFrontier.RingTheory.Smooth.Reduced
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties
public import StacksFrontier.RingTheory.Etale.IndEtaleFibres
public import StacksFrontier.RingTheory.FormalFibres.Localization
public import StacksFrontier.RingTheory.FormallySmooth.Regularity
public import StacksFrontier.RingTheory.GRing.Defs
public import StacksFrontier.RingTheory.GeometricallyRegular.BaseFieldExtension
public import StacksFrontier.RingTheory.Regular.RegularRingHom
public import StacksFrontier.RingTheory.Flat.Nilpotent
public import StacksFrontier.RingTheory.Ideal.SmulTop

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# G-rings, completion and henselization

The G-ring property of a Noetherian ring can be checked at its maximal ideals, the canonical map
from a G-ring to any of its adic completions is regular, and G-rings are preserved by
henselization along an ideal and, for local rings, by henselization and strict henselization.

## Main results

* `isGRing_iff_isRegularRingHom_adicCompletion_at_maximal`: a Noetherian ring is a G-ring if and
  only if the completion map of its localization at every maximal ideal is regular.
* `isRegularRingHom_algebraMap_adicCompletion`: the canonical map from a G-ring to its
  completion with respect to any ideal is regular.
* `isRegularRingHom_of_isLocalization`: a localization map to a Noetherian ring is regular.
* `isGRing_henselization`: the henselization of a G-ring along an ideal is a G-ring.
* `isGRing_iff_isRegularRingHom_completion`: a Noetherian local ring is a G-ring if and only if
  the map to its completion at the maximal ideal is regular.
* `isGRing_henselization_and_strictHenselization`: the henselization and strict henselization of
  a local G-ring are G-rings.

## References

* [H. Matsumura, *Commutative Algebra*, Theorem 79][MatCA]
* [S. Greco, *Two theorems on excellent rings*, Theorem 5.3(i)][Greco]
* [Stacks Project, Tag 07PT](https://stacks.math.columbia.edu/tag/07PT)
* [Stacks Project, Tag 0AH2](https://stacks.math.columbia.edu/tag/0AH2)
* [Stacks Project, Tag 0AH3](https://stacks.math.columbia.edu/tag/0AH3)
* [Stacks Project, Tag 07QR](https://stacks.math.columbia.edu/tag/07QR)
-/

/-! ### Detecting G-rings at maximal ideals -/

section

section

open scoped TensorProduct

universe u v

/-- A flat ring map whose fibres are geometrically regular over the residue fields of the source
is a regular ring homomorphism. -/
public lemma isRegularRingHom_algebraMap_of_geometricallyRegular_fibers
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (h : ∀ p : PrimeSpectrum A,
      Algebra.StacksIsGeometricallyRegular p.asIdeal.ResidueField (p.asIdeal.Fiber B)) :
    IsRegularRingHom (algebraMap A B) := by
  rw [isRegularRingHom_algebraMap_iff]
  refine ⟨?_, fun p _ => ⟨(h ⟨p, inferInstance⟩).isNoetherianRing,
    h ⟨p, inferInstance⟩⟩⟩
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

namespace Stacks.GRing

/-- For a Noetherian local ring `A`, the formal fibres of `A` being geometrically regular is the
same as the map from `A` to its completion at the maximal ideal being a regular ring
homomorphism, for any choice of the two auxiliary universes of `FormalFibersHaveAt`. -/
public lemma formalFibersHaveAt_iff_isRegularRingHom
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    FormalFibersHaveAt.{u, v, v}
      (RingMapProperty.geometricallyRegular :
        RingMapProperty.{max u v, max u v}) A ↔
      IsRegularRingHom
        (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
  let C := AdicCompletion (IsLocalRing.maximalIdeal A) A
  change (∀ q : PrimeSpectrum A,
    RingMapProperty.geometricallyRegular.Holds.{u, u, v, v}
      (Algebra.TensorProduct.includeRight (R := A) (A := C)
        (B := q.asIdeal.ResidueField)).toRingHom) ↔ _
  constructor
  · refine fun h ↦ isRegularRingHom_algebraMap_of_geometricallyRegular_fibers fun q ↦ ?_
    let : Algebra q.asIdeal.ResidueField (C ⊗[A] q.asIdeal.ResidueField) :=
      Algebra.TensorProduct.rightAlgebra
    exact @Algebra.StacksIsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _
      ((RingMapProperty.geometricallyRegular_holds_iff _).mp (h q))
      (Algebra.TensorProduct.commRight A q.asIdeal.ResidueField C).symm
  · intro h q
    rw [isRegularRingHom_algebraMap_iff] at h
    let : Algebra q.asIdeal.ResidueField (C ⊗[A] q.asIdeal.ResidueField) :=
      Algebra.TensorProduct.rightAlgebra
    exact (RingMapProperty.geometricallyRegular_holds_iff _).mpr <|
      @Algebra.StacksIsGeometricallyRegular.of_algEquiv _ _ _ _ _ _ _ _ (h.2 q.asIdeal |>.2)
      (Algebra.TensorProduct.commRight A q.asIdeal.ResidueField C)

end Stacks.GRing

end

end

/-! ### Completions of G-rings -/

section

section

open IsLocalRing
open scoped TensorProduct

universe u

/-- The canonical map from a G-ring to its completion with respect to any ideal is regular. -/
@[stacks 0AH2]
public theorem isRegularRingHom_algebraMap_adicCompletion
    {A : Type u} [CommRing A] (hA : StacksIsGRing A) (I : Ideal A) :
    IsRegularRingHom (algebraMap A (AdicCompletion I A)) := by
  let : IsNoetherianRing A := hA.1
  let : IsNoetherianRing (AdicCompletion I A) := inferInstance
  apply ((isRegularRingHom_tfae_localizations
    (algebraMap A (AdicCompletion I A))).out 3 1).mp
  intro p hp q hq h
  subst p
  let p := q.under A
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q
  let : Algebra R S := Localization.AtPrime.algebraOfLiesOver p q
  have hb := Stacks.FormalFibres.localized_completion_bridge I q
  let : Module.Flat R S := hb.1
  obtain ⟨e, he⟩ := exists_adicCompletion_ringEquiv_of_flat
    (A := R) (B := S) (maximalIdeal R).fg_of_isNoetherianRing hb.2.1 hb.2.2
  let T := AdicCompletion (maximalIdeal S) S
  have hregR : IsRegularRingHom
      (algebraMap R (AdicCompletion (maximalIdeal R) R)) := hA.2 p
  have hregT : IsRegularRingHom
      ((algebraMap S T).comp (algebraMap R S)) := by
    convert hregR.comp_ringEquiv e using 1
    exact RingHom.ext fun r ↦ (he r).symm
  have hff : Module.FaithfullyFlat S T :=
    AdicCompletion.faithfullyFlat_of_le_ringJacobson
      (maximalIdeal S) (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  have hflat : (algebraMap S T).Flat :=
    RingHom.flat_algebraMap_iff.mpr hff.toFlat
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap S T)) := by
    let : Module.FaithfullyFlat S T := hff
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
  exact isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec
    (algebraMap R S) (algebraMap S T) hregT hflat hsurj

end

end

/-! ### G-rings and henselizations of pairs -/

section

universe u v w x y

open IsLocalRing
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

end

/-! ### G-rings and henselizations of local rings -/

section

section

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x

attribute [local instance] Algebra.TensorProduct.rightAlgebra

end

end

end

end
