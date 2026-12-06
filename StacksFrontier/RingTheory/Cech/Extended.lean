module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import StacksFrontier.RingTheory.Cech.Substrate
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The extended alternating Čech complex

Let `R` be a commutative ring, `M` an `R`-module and `f_1, …, f_r ∈ R`. For a finite subset
`S ⊆ {1, …, r}` write `f_S = ∏_{i ∈ S} f_i` and `M_{f_S}` for the localization of `M` at the
powers of `f_S`. The extended alternating Čech complex of `M` has `p`-th term
`C^p(M) = ⨁_{i_0 < ⋯ < i_{p-1}} M_{f_{i_0} ⋯ f_{i_{p-1}}}` for `0 ≤ p ≤ r` and `0` otherwise, and
differential `d^p : C^p(M) → C^{p+1}(M)` whose component at `T = {k_0 < ⋯ < k_p}` is
`∑_j (-1)^j ι(x_{T ∖ k_j})`, where `ι` denotes the localization maps `M_{f_S} → M_{f_T}` for
`S ⊆ T`. Each `d^p` is `R`-linear and `d^{p+1} ∘ d^p = 0`, so this is a complex of `R`-modules.

## Main definitions

* `ExtendedAlternatingCech.Idx`: the index type of `C^p(M)`, the `p`-element subsets of `Fin r`.
* `ExtendedAlternatingCech.cechTermPi`: the term `C^p(M)` for `0 ≤ p ≤ r`, as a product over the
  `p`-element subsets of `Fin r`.
* `ExtendedAlternatingCech.cechD`: the differential `d^p : C^p(M) →ₗ[R] C^{p+1}(M)`.
* `ExtendedAlternatingCech.cechZeroEquiv`: the identification `C^0(M) ≃ₗ[R] M`.
* `ExtendedAlternatingCech.cechX`: the integer-indexed term `C^p(M)` in `ModuleCat R`, which is
  zero outside `0 ≤ p ≤ r`.
* `ExtendedAlternatingCech.cechdSucc`: the integer-indexed differential `C^p(M) ⟶ C^{p+1}(M)`.
* `ExtendedAlternatingCech.cechd`: the integer-indexed differential `C^i(M) ⟶ C^j(M)`.
* `ExtendedAlternatingCech.cechXZeroIso`: the identification `cechX f M 0 ≅ ModuleCat.of R M`.
* `ExtendedAlternatingCech.cechRing`: the ring localization `R_{f_S}`.
* `ExtendedAlternatingCech.ιRing`: the ring localization map `R_{f_S} →ₐ[R] R_{f_T}` for `S ⊆ T`.
* `ExtendedAlternatingCech.mlocREquiv`: the identification of the module localization of `R`
  at `f_S` with `R_{f_S}`.
* `ExtendedAlternatingCech.locUnitEquiv`: localizing a module at a submonoid of units changes
  nothing.

## Main results

* `ExtendedAlternatingCech.cechD_apply`: the componentwise alternating-sum formula for `d^p`.
* `ExtendedAlternatingCech.cechD_comp_cechD`: `d^{p+1} ∘ d^p = 0`.
* `ExtendedAlternatingCech.cechd_succ`, `ExtendedAlternatingCech.cechd_eq_zero_of_ne`: the
  integer-indexed differential is `cechdSucc` in consecutive degrees and zero elsewhere.
* `ExtendedAlternatingCech.cechd_comp_cechd`: `d ∘ d = 0` in the integer grading.
* `ExtendedAlternatingCech.mlocREquiv_cechι`: the module localization maps for `M = R`
  agree with the ring localization maps.

## Implementation notes

The `p`-element subsets of `{1, …, r}` are indexed by the subtype
`Idx r p = {S : Finset (Fin r) // S.card = p}`.
Since this index is finite, `C^p(M)` is modelled as a product rather than a direct sum.

## References

* [Stacks Project, Section 15.30, Tag 0G6F](https://stacks.math.columbia.edu/tag/0G6F)
-/

@[expose] public section

-- Required: the `Idx`/`cechTermPi` `abbrev`s must unfold during unification, both for the
-- `Subsingleton (cechX f M p)` instances and for the index rewrites in the double-sum vanishing
-- lemma below.
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace ExtendedAlternatingCech

universe u
variable {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R)

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- The index type of the term `C^p(M)`: the `p`-element subsets of `{1,...,r}`. -/
abbrev Idx (r p : ℕ) := { S : Finset (Fin r) // S.card = p }

/-- The unique `0`-element subset of `{1,...,r}` is the empty set. -/
instance instUniqueIdxZero : Unique (Idx r 0) where
  default := ⟨∅, Finset.card_empty⟩
  uniq := fun ⟨_, hS⟩ => Subtype.ext (Finset.card_eq_zero.mp hS)

end ExtendedAlternatingCech
