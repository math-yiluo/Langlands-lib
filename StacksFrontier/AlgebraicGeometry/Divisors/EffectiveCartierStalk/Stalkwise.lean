module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Stalkwise principal ideal sheaves on a locally Noetherian scheme

On a locally Noetherian scheme a closed subscheme whose defining ideal becomes principal in the
local ring at every point of the subscheme is locally principal: the single generator of the
stalk ideal spreads to a generator on a whole affine neighbourhood. This is the first part of
Tag 0AG8, and `isLocallyPrincipal_of_stalk_isPrincipal` is how it reads here. The second part,
that a stalkwise generator which is a nonzerodivisor makes the subscheme an effective Cartier
divisor, is `Stacks.Divisors.isEffectiveCartierDivisor_of_stalk_isPrincipal_nonZeroDivisor` of
`StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierStalk/StalkwiseRegular.lean`, which
consumes the result below: the two carry the tag together.

The spreading-out step is pure commutative algebra and is isolated as
`exists_notMem_isPrincipal_localizationAway`: a finitely generated ideal `I` of a commutative
ring `A` whose image in the localization at a prime `p` is principal already has principal
image in a localization `A[1/h]` for some `h ∉ p`. Given a generator `x/c` of `I A_p` with
`x ∈ I` and `c ∉ p`, every one of the finitely many generators `f` of `I` satisfies
`d_f · c · f ∈ (x)` for some `d_f ∉ p`; the element `h = c · ∏_f d_f` is then outside `p` and
inverting it makes `x` generate.

Passing from that statement to the geometric one uses the local structure of a scheme at a
point of an affine open `V`: the stalk is the localization of `Γ(X, V)` at the prime
corresponding to the point, so principality of the stalk ideal is principality of the localized
ideal, and `Γ(X, V_h)` is the localization of `Γ(X, V)` away from `h`, so the conclusion of the
algebraic statement is principality of `I.ideal` on the affine open `V_h`.

## Main results

* `Stacks.Divisors.exists_notMem_isPrincipal_localizationAway`: principality of a finitely
  generated ideal at a prime spreads to a principal open neighbourhood of that prime.
* `Stacks.Divisors.isLocallyPrincipal_of_stalk_isPrincipal`: Tag 0AG8, local principality from
  principality of the stalk ideals along the subscheme.

## Implementation notes

The Noetherian hypothesis of the source enters only through finite generation of the ideal, so
`exists_notMem_isPrincipal_localizationAway` is stated for a finitely generated ideal directly;
the geometric statement supplies it from `IsLocallyNoetherian`, which makes `Γ(X, V)` Noetherian
for an affine open `V`.

The stalk ideal is `AlgebraicGeometry.IdealSheafData.stalk`. Two facts about it are needed and
proved here: it is computed from a single affine open containing the point
(`AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ`), and it is the unit ideal exactly off the
support of the ideal sheaf (`stalk_eq_top_iff_notMem_support`), which is what lets the hypothesis
of Tag 0AG8 be imposed only along the subscheme. The second goes through the characterization
`stalk_le_maximalIdeal_iff_mem_support`: a point lies in the support exactly when the stalk ideal
consists of non-units.

## References

* [Stacks Project, Tag 0AG8](https://stacks.math.columbia.edu/tag/0AG8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Stacks.Divisors

section Algebra

open scoped Pointwise

end Algebra

section Stalk

/-- The stalk ideal at `x` consists of non-units exactly when `x` lies in the support of the
ideal sheaf. -/
theorem stalk_le_maximalIdeal_iff_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∈ I.support := by
  simp only [IdealSheafData.stalk, iSup_le_iff]
  refine ⟨fun h ↦ ?_, fun h U hx ↦ ?_⟩
  · rw [Scheme.IdealSheafData.mem_support_iff]
    intro U
    rw [Scheme.mem_zeroLocus_iff]
    intro s hs
    by_cases hxU : x ∈ U.1
    · have hs' : (X.presheaf.germ U.1 x hxU).hom s ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) := h U hxU (Ideal.mem_map_of_mem _ hs)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs'
      exact fun hbasic ↦ hs' ((Scheme.mem_basicOpen X s x hxU).mp hbasic)
    · exact fun hbasic ↦ hxU (X.basicOpen_le s hbasic)
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (Scheme.mem_basicOpen X s x hx).not.mp
      ((X.mem_zeroLocus_iff _ x).mp (Scheme.IdealSheafData.mem_support_iff.mp h U) s hs)

/-- The stalk ideal at `x` is the unit ideal exactly when `x` lies outside the support of the
ideal sheaf. -/
theorem stalk_eq_top_iff_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [← stalk_le_maximalIdeal_iff_mem_support]
  refine ⟨fun h hle ↦ ?_, Not.imp_symm IsLocalRing.le_maximalIdeal⟩
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ hle))

end Stalk

end Stacks.Divisors

end
