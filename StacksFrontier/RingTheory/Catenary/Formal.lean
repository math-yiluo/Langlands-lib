module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ENat.Monoid
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.AdicCompletion.Algebraization
public import StacksFrontier.RingTheory.AdicCompletion.FiniteAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction
import StacksFrontier.Topology.Dimension.DimensionFunction
import StacksFrontier.Topology.Noetherian.CatenaryOpenCovering
public import StacksFrontier.RingTheory.Catenary.Basic
public import StacksFrontier.RingTheory.CohenMacaulay.Catenary
public import StacksFrontier.RingTheory.CohenMacaulay.Localization
public import StacksFrontier.RingTheory.CompleteIntersection.Basic
public import StacksFrontier.RingTheory.Equidimensional.FlatLocal
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.Topology.Dimension.CatenaryAdditive
public import StacksFrontier.Topology.Dimension.Equidimensional
public import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
public import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Formally catenary local rings

A local ring is *formally catenary* when, after completion, the quotient by the extension of each
minimal prime has equidimensional spectrum. Formal catenarity is equivalent to universal
catenarity for Noetherian local rings; this is Ratliff's theorem, and both implications are proved
here.

## Main definitions

* `IsFormallyCatenary`: the formally catenary property for local rings.

## Main results

* `isUniversallyCatenary_of_isFormallyCatenary` (Stacks 0AW5): a formally catenary Noetherian
  local ring is universally catenary.
* `not_isUniversallyCatenary_of_not_isFormallyCatenary` (Stacks 0AW3): a Noetherian local ring
  which is not formally catenary is not universally catenary.
* `isUniversallyCatenary_iff_isFormallyCatenary` (Stacks 0AW6): Ratliff's theorem, that the two
  properties agree for a Noetherian local ring.

## Implementation notes

The completion is the adic completion at the maximal ideal. The source restricts the definition to
Noetherian local rings, but Noetherianity is not needed to *form* this condition and is therefore
left to the results that use it.

Equidimensionality is spelled topologically, as `TopologicalSpace.Equidimensional` of the prime
spectrum. This is the dominant convention in this repository and the one used by the results in
this section. `StacksFrontier.RingTheory.Equidimensional.FlatLocal`, which carries Stacks 0AW4,
states its two clauses with its own ring-theoretic `SpecEquidimensional`; the two agree by
`specEquidimensional_iff_equidimensional`, and Stacks 0AW5 consumes Stacks 0AW4 through that
file's `specEquidimensional_quotients_and_isCatenary_of_flat_local`, the topological packaging of
both clauses.

Stacks 0AW3 rests on Stacks 0ALR, the algebraization of a quotient of an adic completion whose
conormal module is annihilated by a power of the ideal; that is
`exists_finiteType_algEquiv_adicCompletion_of_cotangent_annihilated` of
`StacksFrontier.RingTheory.AdicCompletion.Algebraization` and is used through the local
`exists_finiteType_algEquiv_adicCompletion_quotient`.

That completion at the maximal ideal leaves the Krull dimension of a Noetherian local ring
unchanged is Stacks 07NV, taken from `ringKrullDim_adicCompletion_maximalIdeal` in
`StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties`, where the tag is registered.

Completeness of a Noetherian local ring is expressed by precompleteness for its maximal ideal, as
in Stacks 07PJ and 07PX. That a complete Noetherian local ring is universally catenary is
Stacks 032C, and also part of Stacks 07QW, the standard classes of excellent rings; it is proved
here as `isUniversallyCatenary_of_isPrecomplete_maximalIdeal` from the Cohen structure theorem
(`IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries`) and the
Cohen-Macaulay criterion `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ`,
since excellence itself is not part of the conceptual tree.

## References

* [Stacks Project, Tag 0AW2](https://stacks.math.columbia.edu/tag/0AW2)
* [Stacks Project, Tag 0AW3](https://stacks.math.columbia.edu/tag/0AW3)
* [Stacks Project, Tag 0AW5](https://stacks.math.columbia.edu/tag/0AW5)
* [Stacks Project, Tag 0AW6](https://stacks.math.columbia.edu/tag/0AW6)
* [Stacks Project, Tag 032C](https://stacks.math.columbia.edu/tag/032C)
* [Ratliff]
-/

universe u

section FormallyCatenaryIsUniversallyCatenary

open TopologicalSpace IrreducibleClosedsCodim
open scoped TensorProduct

/-! ### Translating between the catenarity predicates -/

/-! ### Catenarity along localizations -/

/-! ### Complete Noetherian local rings are universally catenary

This is the part of Stacks 07QW that Stacks 0AW5 consumes, re-derived from the Cohen structure
theorem: a complete Noetherian local ring is a quotient of a power series ring over a field or a
Cohen ring, hence of a regular local ring, and a regular local ring is Cohen-Macaulay with full
support, so Stacks 00NM applies. -/

public theorem isUniversallyCatenary_of_forall_isMaximalCohenMacaulay
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p)) :
    Ring.IsUniversallyCatenary R := by
  apply Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ (M := R)
  · intro p _
    let e : LocalizedModule p.asIdeal.primeCompl R ≃ₗ[Localization.AtPrime p.asIdeal]
        Localization.AtPrime p.asIdeal :=
      (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R)
        (Algebra.linearMap R (Localization.AtPrime p.asIdeal))).extendScalarsOfIsLocalization
          p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e,
      Module.supportDim_self_eq_ringKrullDim]
    exact hR p.asIdeal
  · rw [Module.support_eq_zeroLocus,
      Module.annihilator_eq_bot.2 (inferInstance : FaithfulSMul R R),
      PrimeSpectrum.zeroLocus_bot]

public theorem isUniversallyCatenary_of_isRegularLocalRing
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : Ring.IsUniversallyCatenary R :=
  isUniversallyCatenary_of_forall_isMaximalCohenMacaulay R fun p _ =>
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).2).of_isLocalization_atPrime p (Localization.AtPrime p)

/-- **A Noetherian complete local ring is universally catenary.** This is the last assertion of
Stacks 032C, which is registered on `cohen_structure_consequences` in
`StacksFrontier.RingTheory.CompleteLocalRing.QuotientOfRegular`, together with the statements on
power series rings and on quotients of regular local rings that precede it.

By the Cohen structure theorem it is a quotient of a power series ring over a field or over a
Cohen ring, hence of a regular local ring; a regular local ring is Cohen-Macaulay with full
support, so [Stacks, Tag 00NM] applies, and universal catenarity passes to quotients.

Completeness is asked for as precompleteness for the maximal ideal, as in [Stacks, Tag 07PJ]; the
Hausdorff half is automatic for a Noetherian local ring, so a ring carrying
`IsAdicComplete (IsLocalRing.maximalIdeal R) R` satisfies the hypothesis by inference. -/
theorem isUniversallyCatenary_of_isPrecomplete_maximalIdeal
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] : Ring.IsUniversallyCatenary R := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := IsAdicComplete.mk
  obtain ⟨n, Λ, _, _, hΛ, f, hf⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).2
      (Ideal.fg_of_isNoetherianRing _)
  have : IsRegularLocalRing Λ := by
    rcases hΛ with hΛ | hΛ
    · let : Field Λ := hΛ.toField
      infer_instance
    · have : StacksIsCohenRing Λ := hΛ
      infer_instance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) Λ) := MvPowerSeries.isRegularLocalRing Λ n
  exact Ring.IsUniversallyCatenary.of_surjective hf
    (isUniversallyCatenary_of_isRegularLocalRing (MvPowerSeries (Fin n) Λ))

/-! ### Completion of a quotient -/

/-! ### Minimal primes and dimensions over a polynomial ring -/

/-! ### Descending catenarity along the completion -/

end FormallyCatenaryIsUniversallyCatenary

section UniversalCatenarityImpliesFormalCatenarity

open IsLocalRing

/-! ### Reduction to a local domain with a nonequidimensional completion -/

/-! ### Dimensions of the components of a spectrum -/

/-! ### Algebraizing a one-dimensional component of the completion -/

/-! ### Cutting a deficient component down to dimension one -/

/-! ### Heights along a dominant finite-type map -/

/-! ### Stacks 0AW3 and Ratliff's equivalence -/

end UniversalCatenarityImpliesFormalCatenarity
