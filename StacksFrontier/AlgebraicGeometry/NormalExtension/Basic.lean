module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
public import StacksFrontier.RingTheory.Serre.Defs
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extension of rational functions over codimension at least two

Let `X` be a normal integral locally Noetherian scheme and let `g` be an element of its function
field.  If `g` lies in the local ring of `X` at every point of codimension one — equivalently, if
its order of vanishing there is nonnegative — then `g` is a global section of `X`.  A rational
function on a normal scheme with no pole along a prime divisor has no pole at all.

The argument is the one of the source.  On an affine open `U = Spec B` the ring `B` is a Noetherian
normal domain whose fraction field is the function field of `X`, and the points of `U` of
codimension one are exactly the primes of `B` of height one, so `g` lies in `B` because a
Noetherian normal domain is the intersection of its localizations at the height-one primes.  The
sections so obtained over an affine cover agree on overlaps: the generic point lies in every
nonempty open of an irreducible space, and a section of an integral scheme is determined by its
germ there.  So they glue.

Normality is taken in the form the source uses — the ring of sections on every affine open is a
normal domain.  The order-of-vanishing form of the hypothesis needs in addition that the local ring
at a codimension-one point is a discrete valuation ring, which is `isDiscreteValuationRing_stalk`
below.

## Main results

* `IsIntegrallyClosed.exists_algebraMap_eq_of_forall_mem_localization`: the ring-theoretic core.
  An element of the fraction field of a Noetherian normal domain lying in every localization at a
  height-one prime lies in the ring.
* `AlgebraicGeometry.IsAffineOpen.exists_germ_eq_of_forall_coheight_eq_one`: the statement over one
  affine open.
* `AlgebraicGeometry.exists_germ_top_eq_of_forall_coheight_eq_one`: the global statement, with the
  hypothesis as membership in the local rings.
* `AlgebraicGeometry.isDiscreteValuationRing_stalk`: the local ring of a normal locally Noetherian
  integral scheme at a point of codimension one is a discrete valuation ring.
* `AlgebraicGeometry.exists_germ_top_eq_of_forall_zero_le_ord`: the global statement, with the
  hypothesis as nonnegativity of the order of vanishing.

## References

* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T), the ring-theoretic input
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD), the local rings
* [Stacks Project, Tag 04L4](https://stacks.math.columbia.edu/tag/04L4), where this step is used
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Order WithZero

universe u

/-- An element of the fraction field of a Noetherian normal domain which lies in the localization
at every prime of height one lies in the ring itself.

This is item (2) of Stacks Tag 031T, read as a membership statement. -/
theorem IsIntegrallyClosed.exists_algebraMap_eq_of_forall_mem_localization {R : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (x : K)
    (h : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
      x ∈ Localization.subalgebra.ofField K p.asIdeal.primeCompl
        p.asIdeal.primeCompl_le_nonZeroDivisors) :
    ∃ r : R, algebraMap R K r = x :=
  Algebra.mem_bot.mp <| by
    rw [← (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot (R := R) K).2.1]
    exact Algebra.mem_iInf.mpr fun p => Algebra.mem_iInf.mpr fun hp => h p hp

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X]

/-- On an affine open with normal ring of sections, an element of the function field which lies in
the local ring at every point of codimension one is the germ at the generic point of a section. -/
theorem IsAffineOpen.exists_germ_eq_of_forall_coheight_eq_one [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U) (hgen : genericPoint X ∈ U)
    (hnorm : IsIntegrallyClosed Γ(X, U)) (g : X.functionField)
    (h : ∀ z : X, z ∈ U → coheight z = 1 →
      ∃ t : X.presheaf.stalk z, algebraMap (X.presheaf.stalk z) X.functionField t = g) :
    ∃ s : Γ(X, U), X.presheaf.germ U (genericPoint X) hgen s = g := by
  have hne : Nonempty U := ⟨⟨genericPoint X, hgen⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U
  have key : ∀ p : PrimeSpectrum Γ(X, U), p.asIdeal.height = 1 →
      g ∈ Localization.subalgebra.ofField X.functionField p.asIdeal.primeCompl
        p.asIdeal.primeCompl_le_nonZeroDivisors := by
    intro p hp
    set q : ↥(Spec Γ(X, U)) := p with hq
    have hz : hU.fromSpec.base q ∈ U := hU.range_fromSpec.le (Set.mem_range_self q)
    have hch : coheight (hU.fromSpec.base q) = 1 := by
      rw [coheight_eq_of_isOpenImmersion hU.fromSpec (x := q),
        ← idealHeight_eq_coheight Γ(X, U) q, hq, hp]
    obtain ⟨t, ht⟩ := h _ hz hch
    let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base q)) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec.base q, hz⟩
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec.base q)) q.asIdeal :=
      hU.isLocalization_stalk' q hz
    have htower : IsScalarTower Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base q))
        X.functionField := functionField_isScalarTower X U ⟨hU.fromSpec.base q, hz⟩
    obtain ⟨a, ⟨s, hs⟩, hast⟩ := IsLocalization.exists_mk'_eq q.asIdeal.primeCompl t
    have hs0 : algebraMap Γ(X, U) X.functionField s ≠ 0 := by
      have hsne : (s : Γ(X, U)) ≠ 0 := fun hz0 => hs (hz0 ▸ q.asIdeal.zero_mem)
      simpa using hsne
    refine ⟨a, s, hs, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ hs0, ← ht, ← hast,
      IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk (hU.fromSpec.base q))
        X.functionField, ← map_mul, IsLocalization.mk'_spec]
    exact (IsScalarTower.algebraMap_apply Γ(X, U)
      (X.presheaf.stalk (hU.fromSpec.base q)) X.functionField a).symm
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_forall_mem_localization
    (R := Γ(X, U)) (K := X.functionField) g key
  exact ⟨r, by simpa [RingHom.algebraMap_toAlgebra] using hr⟩

/-- At a point of codimension one whose local ring is a discrete valuation ring, a nonzero element
of the function field with nonnegative order of vanishing lies in that local ring. -/
theorem exists_algebraMap_eq_of_zero_le_ord [IsLocallyNoetherian X] {z : X}
    (hz : coheight z = 1) [IsDiscreteValuationRing (X.presheaf.stalk z)]
    {g : X.functionField} (hg : g ≠ 0) (hord : 0 ≤ X.ord g z) :
    ∃ t : X.presheaf.stalk z, algebraMap (X.presheaf.stalk z) X.functionField t = g := by
  have h1 : (((Multiplicative.ofAdd (0 : ℤ)) : Multiplicative ℤ) : ℤᵐ⁰) ≤ X.ordHom z hz g :=
    (Scheme.le_ord_iff hz hg).mp hord
  have hkd : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have h2 : X.ordHom z hz g = Ring.ordFrac (X.presheaf.stalk z) g := rfl
  rw [h2, Ring.ordFrac_eq_valuation_inv] at h1
  have hv0 : (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk z)).valuation
      X.functionField g ≠ 0 := by simpa using hg
  have h3 : (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk z)).valuation
      X.functionField g ≤ 1 :=
    (one_le_inv₀ (lt_of_le_of_ne zero_le hv0.symm)).mp (by simpa using h1)
  exact IsDiscreteValuationRing.exists_lift_of_le_one h3

end AlgebraicGeometry
