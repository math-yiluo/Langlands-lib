module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.CohenMacaulay.OpenLocus
public import StacksFrontier.RingTheory.Dualizing.CohenMacaulayFromModule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The Cohen--Macaulay locus of a ring with a dualizing complex

Let `A` be a Noetherian ring with a dualizing complex `ω`. The set of primes `𝔭` at which the
local ring `A_𝔭` is Cohen--Macaulay is a dense open subset of `Spec(A)`.

Openness is read off the supports of the cohomology modules of `ω`. Derived extension of scalars
along `A → A_𝔭` is flat, so it commutes with cohomology, whence `H^i(ω_𝔭)` vanishes exactly when
`𝔭` avoids `Supp_A H^i(ω)`; and `A_𝔭` is Cohen--Macaulay exactly when `ω_𝔭` has cohomology in at
most one degree, which is [Stacks, Tag 0AWS] read through the criterion of [Stacks, Tag 0B5A].
Since `ω` is bounded, those supports are finitely many closed sets, and "at most one of them
contains `𝔭`" cuts out a finite intersection of their complements around any such `𝔭`.

Density needs no dualizing complex: a minimal prime has `dim(A_𝔭) = 0`, so `A_𝔭` is
Cohen--Macaulay, and a set of primes containing every minimal prime meets every nonempty open,
because every prime specializes from a minimal prime below it.

## Main results

* `Dualizing.isZero_homology_localizationAtPrime_iff_notMem_support` identifies vanishing of the
  cohomology of the localized complex with avoidance of the support.
* `Dualizing.exists_homology_concentrated_of_isMaximalCohenMacaulay_self` is the implication
  (1) ⇒ (2) of [Stacks, Tag 0AWS].
* `Dualizing.isMaximalCohenMacaulay_localizationAtPrime_iff_notMem_support` is the pointwise
  criterion that openness is read off.
* `Dualizing.isOpen_setOf_isMaximalCohenMacaulay_of_isDualizingComplex` and
  `Dualizing.dense_setOf_isMaximalCohenMacaulay` are the two halves.
* `Dualizing.isOpen_and_dense_setOf_isMaximalCohenMacaulay_of_isDualizingComplex` is Tag 0EHT,
  and `Dualizing.isOpen_and_dense_setOf_isCohenMacaulayLocalRingPropForm` restates it in
  Definition 00NC's spelling.

## Implementation notes

Cohen--Macaulayness of the local ring `A_𝔭` is written `Module.IsMaximalCohenMacaulay` of
`Localization.AtPrime 𝔭` over itself, the spelling the other Cohen--Macaulay-locus statements of
this library use (tags 00RF, 00RG, 00RH); it agrees with Definition 00NC's condition at `𝔭` by
`Dualizing.isCohenMacaulayAtMaximalIdeal_self_iff_isMaximalCohenMacaulay` together with
`Dualizing.isCohenMacaulayLocalRingPropForm_iff_isCohenMacaulayAtMaximalIdeal`. "Dense open" is
the conjunction of `IsOpen` and `Dense`.

The dualizing complex is an argument rather than an existentially bound witness; since the
conclusion does not mention it, the two readings are equivalent and this one is the usable form.

Vanishing of `H^i(ω_𝔭)` is turned into a statement about `Supp_A H^i(ω)` without ever needing the
`A_𝔭`-module structure on the base change: being a subsingleton depends only on the underlying
type, so the additive comparison `Dualizing.extendScalarsCarrierAddEquiv` between the extension
of scalars and the tensor product suffices, and the tensor product is a localization of modules
by `tensorProduct_isLocalizedModule`, whose vanishing is avoidance of the support by
`Module.notMem_support_iff`. The intervening universe lift is invisible to supports by
`LinearEquiv.support_eq`. In particular no finiteness of the cohomology is used for that step.

The source argues openness by choosing one `f ∉ 𝔭` killing all the other cohomology modules, so
that `D(f)` lies in the locus. The finite intersection of support complements used here is that
`D(f)`, before a generator of the ideal is chosen; nothing in the argument needs the single
element.

## References

* [Stacks Project, Tag 0EHT](https://stacks.math.columbia.edu/tag/0EHT)
* [Stacks Project, Tag 0EHS](https://stacks.math.columbia.edu/tag/0EHS)
* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-! ### Bookkeeping -/

/-- Shifting reindexes the vanishing of cohomology. -/
theorem isZero_homology_shift_iff {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{max u v} A)) (m i j : ℤ) (hij : m + i = j) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj (K⟦m⟧)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) j).obj K) :=
  (((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) 0).shiftIso
    m i j hij).app K).isZero_iff

/-- For a local ring over itself the dimension of the support is the Krull dimension, so the
Cohen--Macaulay conditions of Definitions 00N3 and 00NF agree. -/
theorem isCohenMacaulayAtMaximalIdeal_self_iff_isMaximalCohenMacaulay
    (R : Type*) [CommRing R] [IsLocalRing R] :
    Module.IsCohenMacaulayAtMaximalIdeal R R ↔ Module.IsMaximalCohenMacaulay R R := by
  change (Module.stacksDepth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) = Module.supportDim R R ↔
    (Module.stacksDepth R (IsLocalRing.maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R
  rw [Module.supportDim_self_eq_ringKrullDim]

/-! ### Cohen--Macaulayness forces the cohomology into one degree -/

/-- **Stacks Project, Tag 0AWS, the implication (1) ⇒ (2).** Over a Cohen--Macaulay Noetherian
local ring a dualizing complex has cohomology in at most one degree: the criterion of
[Stacks, Tag 0B5A] puts `Ext` into the normalized shift in at most one degree, and derived Hom
out of the ring is the identity, so that `Ext` is the cohomology. -/
theorem exists_homology_concentrated_of_isMaximalCohenMacaulay_self
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max u v} A)) (hK : IsDualizingComplex K)
    (hCM : Module.IsMaximalCohenMacaulay A A) :
    ∃ d : ℤ, ∀ i : ℤ, i ≠ d →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K) := by
  obtain ⟨m, hm⟩ := exists_isNormalizedDualizingComplex_shift.{u, v} K hK
  have hlift : Module.IsCohenMacaulayAtMaximalIdeal A (ULift.{v} A) := by
    change (Module.stacksDepth A (IsLocalRing.maximalIdeal A) (ULift.{v} A) : WithBot ℕ∞) =
      Module.supportDim A (ULift.{v} A)
    rw [Module.depth_eq_depth_of_linearEquiv (IsLocalRing.maximalIdeal A)
        (ULift.moduleEquiv (R := A) (M := A)),
      Module.supportDim_eq_of_equiv (ULift.moduleEquiv (R := A) (M := A))]
    exact (isCohenMacaulayAtMaximalIdeal_self_iff_isMaximalCohenMacaulay A).mpr hCM
  have hpair := ((isCohenMacaulay_iff_ext_concentrated.{u, v} (M := ULift.{v} A)
    (K⟦-m⟧) hm).out 1 2).mp hlift
  have htransfer : ∀ i : ℤ,
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K) →
      Nontrivial (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))) (K⟦-m⟧) (m + i)) := by
    intro i hi
    obtain ⟨x, y, hxy⟩ : Nontrivial
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) (m + i)).obj (K⟦-m⟧)) :=
      not_subsingleton_iff_nontrivial.mp fun h => hi
        ((isZero_homology_shift_iff.{u, v} K (-m) (m + i) i (by omega)).mp
          (ModuleCat.isZero_iff_subsingleton.mpr h))
    exact ⟨(extULiftRingLinearEquiv.{u, v} A (K⟦-m⟧) (m + i)).symm x,
      (extULiftRingLinearEquiv.{u, v} A (K⟦-m⟧) (m + i)).symm y,
      (extULiftRingLinearEquiv.{u, v} A (K⟦-m⟧) (m + i)).symm.injective.ne hxy⟩
  by_cases hall : ∀ i : ℤ,
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)
  · exact ⟨0, fun i _ => hall i⟩
  · push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    refine ⟨k₀, fun i hi => ?_⟩
    by_contra hz
    have heq := hpair (m + i) (m + k₀) (htransfer _ hz) (htransfer _ hk₀)
    omega

/-! ### Localizing the cohomology -/

/-! ### The pointwise criterion -/

/-! ### Openness -/

/-! ### Density -/

/-! ### Tag 0EHT -/

end Dualizing

end
