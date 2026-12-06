module

import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StacksCore.LinearAlgebra.Matrix.CommSemiring
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
import StacksFrontier.RingTheory.MinimalPrimes.Reduced
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Serre's criterion: a Noetherian ring is reduced iff it has `(R_0)` and `(S_1)`

Throughout, `R` is a Noetherian commutative unital ring. For a prime ideal `p ⊂ R`, `R_p` is
the localization of `R` at `p`, `dim (R_p)` its Krull dimension — equal to the height of `p` —
and `depth (R_p)` the depth of the local ring `R_p` with respect to its maximal ideal `p R_p`,
i.e. the length of a maximal `p R_p`-regular sequence in `R_p`.

The main result (Stacks Tag 031R, Lemma 10.157.3) is that a Noetherian ring `R` is reduced if
and only if it has both property `(R_0)` and property `(S_1)`.

## Conventions

* `R` is *reduced* if it has no nonzero nilpotent elements, i.e. `x ^ n = 0` with `n ≥ 1`
  implies `x = 0` (Mathlib: `IsReduced`).
* `R` has property `(R_0)` if for every prime `p` of height `0` — equivalently every minimal
  prime — the local ring `R_p` is a regular local ring; for a height-`0` prime that is the same
  as being a field. More generally `R` has `(R_k)` if `R_p` is regular for every prime of
  height `≤ k` (Stacks Definition 10.157.1, Tag 031P); only `k = 0` is used below.
* `R` has property `(S_1)` if `depth (R_p) ≥ min 1 (dim (R_p))` for every prime `p`. More
  generally `R` has `(S_k)` if `depth (R_p) ≥ min k (dim (R_p))` for every prime `p`
  (Tag 031P); only `k = 1` is used below.
* All primes are proper prime ideals, and "minimal prime" means a minimal element of the set of
  primes, equivalently a prime of height `0`.
* Depth is taken over the maximal ideal of the local ring `R_p`, and by convention the depth of
  the zero module is `+∞`. These conventions do not affect the case `k = 1` used here, where
  the only nontrivial requirement is at primes of height `≥ 1`.
* For a prime `p` one has `dim (R_p) = height p`; in Mathlib, `Ideal.height`, with
  `IsLocalization.AtPrime.ringKrullDim_eq_height` recording
  `(p.height : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p)`. Property `(S_1)` is
  therefore phrased directly with `p.height` in place of `dim (R_p)`.
-/

@[expose] public section

open Ring

/-- If `q` is the annihilator of `y`, then `r ∈ q` iff `r * y = 0`. -/
private theorem mem_iff_mul_eq_zero_of_eq_colon {S : Type*} [CommRing S] {q : Ideal S} {y : S}
    (hy : q = (⊥ : Submodule S S).colon {y}) (r : S) : r ∈ q ↔ r * y = 0 := by
  rw [hy, Submodule.mem_colon_singleton]
  simp [Submodule.mem_bot, smul_eq_mul]

/-- In a reduced Noetherian ring, every associated prime is a minimal prime. -/
private theorem assoc_mem_minimalPrimes_of_isReduced {S : Type*} [CommRing S]
    [IsNoetherianRing S] [IsReduced S] (q : Ideal S) (hq : q ∈ associatedPrimes S S) :
    q ∈ minimalPrimes S := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hq
  obtain ⟨hp, x, hx⟩ := hq
  have := hp
  have hmemq := mem_iff_mul_eq_zero_of_eq_colon hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hp.ne_top (Ideal.eq_top_iff_one _ |>.mpr ((hmemq 1).mpr (by simp)))
  have hxnil : x ∉ nilradical S := by
    rw [nilradical_eq_zero S]; simpa using hx0
  rw [nilradical_eq_sInf_minimalPrimes] at hxnil
  rw [Submodule.mem_sInf] at hxnil
  push Not at hxnil
  obtain ⟨p0, hp0mem, hxp0⟩ := hxnil
  obtain ⟨⟨hp0prime, _⟩, hp0min⟩ := hp0mem
  have : Ideal.IsPrime p0 := hp0prime
  have hqsub : q ≤ p0 := by
    intro r hr
    have : r * x ∈ p0 := by rw [(hmemq r).mp hr]; exact p0.zero_mem
    rcases hp0prime.mem_or_mem this with h | h
    · exact h
    · exact absurd h hxp0
  have hp0q : p0 ≤ q := hp0min ⟨hp, bot_le⟩ hqsub
  have hqp0 : q = p0 := le_antisymm hqsub hp0q
  rw [hqp0]
  exact ⟨⟨hp0prime, bot_le⟩, hp0min⟩

/-- A reduced Noetherian local ring of positive Krull dimension has a regular element in its
maximal ideal. -/
public theorem exists_regular_mem_maximalIdeal {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsReduced S] (hpos : 0 < ringKrullDim S) :
    ∃ t ∈ IsLocalRing.maximalIdeal S, IsSMulRegular S t := by
  by_contra hcon
  push Not at hcon
  have hmsub : (IsLocalRing.maximalIdeal S : Set S) ⊆ ⋃ p ∈ associatedPrimes S S, (p : Set S) := by
    rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors S]
    intro t ht
    simp only [Set.mem_compl_iff, SetLike.mem_coe]
    intro htnzd
    exact hcon t ht (Module.Flat.isSMulRegular_of_nonZeroDivisors htnzd)
  set sFin := (associatedPrimes.finite S S).toFinset with hsFin
  have hbiUnion : (⋃ p ∈ associatedPrimes S S, (p : Set S))
      = ⋃ i ∈ (sFin : Set (Ideal S)), ((id i : Ideal S) : Set S) := by
    rw [hsFin]; simp
  rw [hbiUnion] at hmsub
  obtain ⟨q0, hq0⟩ := associatedPrimes.nonempty S S
  have hprime_all : ∀ i ∈ sFin, i ≠ q0 → i ≠ q0 → (id i).IsPrime := by
    intro i hi _ _
    rw [hsFin, Set.Finite.mem_toFinset] at hi
    exact hi.isPrime
  obtain ⟨q, hqFin, hmq⟩ := (Ideal.subset_union_prime q0 q0 hprime_all).mp hmsub
  rw [hsFin, Set.Finite.mem_toFinset] at hqFin
  have hqle : q ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hqFin.isPrime.ne_top
  have hqeq : q = IsLocalRing.maximalIdeal S := le_antisymm hqle hmq
  have hqmin : q ∈ minimalPrimes S := assoc_mem_minimalPrimes_of_isReduced q hqFin
  have := hqFin.isPrime
  have hqheight : q.height = 0 := Ideal.height_eq_zero_iff.mpr hqmin
  have hheightdim := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
  rw [← hqeq, hqheight] at hheightdim
  rw [← hheightdim] at hpos
  exact absurd hpos (by simp)

end
