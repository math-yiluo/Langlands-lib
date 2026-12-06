module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.LinearMap
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Depth and the vanishing of `Ext` groups
-/

/-!
# Depth and the vanishing of `Ext` groups

Stacks Tag 00LW (Lemma 10.72.5).

Let `R` be a commutative Noetherian local ring with maximal ideal `𝔪` and residue
field `κ = R/𝔪`, and let `M` be a nonzero finite (finitely generated) `R`-module.
Then
  `depth(M) = min { i ∈ ℕ | Ext^i_R(κ, M) ≠ 0 }`.

Equivalently, writing `i(M)` for the smallest integer `i ≥ 0` with
`Ext^i_R(κ, M)` nonzero, this minimum exists and `depth(M) = i(M)`.
-/

@[expose] public section

-- * `depth(M)` is the `𝔪`-depth of `M`, i.e. the supremum of the lengths of
--   `M`-regular sequences contained in `𝔪`. This is `Module.depthSup R 𝔪 M : ℕ∞`.
--
-- * `Ext^i_R(κ, M)` is the categorical Ext group
--   `CategoryTheory.Abelian.Ext (ModuleCat.of R κ) (ModuleCat.of R M) i`, an
--   abelian group. "Nonzero" means this group is `Nontrivial`.
--
-- * The residue field `κ = R/𝔪` is represented as the `R`-module
--   `R ⧸ IsLocalRing.maximalIdeal R`.
--
-- * The hypothesis "`M` is nonzero" is encoded as `Nontrivial M`.
--
-- * The statement is self-contained: it asserts that the set of indices `i` with
--   `Ext^i_R(κ, M) ≠ 0` has a least element `n` (so the minimum exists, capturing
--   that the depth is finite), and that `depth(M)` equals the cast of `n` into
--   `ℕ∞`.

open CategoryTheory CategoryTheory.Abelian
universe u

-- We reuse the Mathlib definitions `Module.depthSup` and `CategoryTheory.Abelian.Ext`.
-- No new definitions are required; we record the relevant data through the
-- statement below. `R` and `M` are taken in the same universe `u` so that
-- `ModuleCat.of R (R ⧸ 𝔪)` and `ModuleCat.of R M` live in the same category.

/-
## Proof outline (Stacks Tag 00LW) and decomposition into sub-lemmas

Write `𝔪 = IsLocalRing.maximalIdeal R`, `κ = R ⧸ 𝔪`, and for an `R`-module `N`
write `i(N)` for the least `i` with `Ext^i(κ, N) ≠ 0`. The theorem is
`depth(M) = i(M)`, including the assertion that both are finite.

The proof is decomposed into three named sub-lemmas, mirroring the three pieces
the assembly needs:

  (A) `Module.depthSup_eq_natCast` : the depth of a nonzero finite module over a
      Noetherian local ring is a finite natural number, `depth(M) = (d : ℕ∞)`.
      (Stacks Tag 0AUJ + Nakayama: `M ≠ 𝔪 M`, so every `M`-regular sequence in
      `𝔪` has length `≤ dim M < ∞`.)

  (B) `ext_nontrivial_of_depth_eq` : if `depth(M) = (d : ℕ∞)` then
      `Ext^d(κ, M) ≠ 0` (the membership `d ∈ S`).  This is the heart: induction
      on `d` using the smul short exact sequence and the Ext long exact sequence.

  (C) `ext_eq_zero_of_lt_depth` : if `depth(M) = (d : ℕ∞)` then for every `j < d`
      we have `Ext^j(κ, M) = 0` (the lower bound).  Same induction.

From (A) we obtain `d` with `depth(M) = d`; then `(B)` gives `d ∈ S` and `(C)`
gives `d ≤ i` for every `i ∈ S`, i.e. `IsLeast S d`.  Combined with `depth = d`
this is exactly the theorem.
-/

-- Abbreviation used throughout: the Ext group `Ext^i(κ, M)`.
-- We keep it inline in the statements below to avoid section-variable issues.

/- ============================================================================
   Helper lemmas feeding the simultaneous induction proving (B) and (C).
   These are the next-layer subgoals (left unproved below).  The crucial
   STRUCTURAL point: (B) and (C) are entangled — (B) at stage `d+1` needs the
   subsingleton `Ext^d(κ,M)=0` which is (C) at the SAME stage `d+1`, while (C)
   at `d+1` needs (B)/(C) at the strictly smaller stage `d` applied to the
   quotient `M/xM`.  We therefore prove the combined statement
   `ext_depth_combined` by ONE induction on `d`, and derive both (B) and (C)
   from it.  The analytic kernel is the depth recurrence (Stacks 090R). -/

/- ============================================================================
   Sub-lemmas for the HARD direction of the depth recurrence (`depth_recurrence`,
   Stacks 090R).  The genuinely non-circular kernel is:
   - (C) zero-divisors = ⋃ associated primes (`isSMulRegular_iff_forall_notMem_associatedPrimes`);
   - permutability of regular sequences in the local case
     (Mathlib's `IsLocalRing.isRegular_of_perm`);
   - the exchange induction on length producing a regular sequence with a
     prescribed regular head (`exists_isRegular_cons_of_isRegular`).
   NO use of the Ext characterization of depth (that is downstream of this lemma):
   all are module-theoretic / associated-prime statements, strictly smaller than
   `depth_recurrence`. -/

/-- **(C) Zero-divisors are the union of associated primes.** For a Noetherian
ring `R` and a nonzero finite `R`-module `N`, an element `a` is `N`-regular iff
it lies in no associated prime of `N`.

*Proof.* (⇒) if `a ∈ 𝔭 = Ann(z)` with `z ≠ 0` then `a • z = 0`, so `a` is not
regular. (⇐) if `a` is not regular, `a • z = 0` for some `z ≠ 0`; the cyclic
submodule `R • z ≅ R/Ann(z)` is nonzero hence has an associated prime `𝔭`, and
`𝔭 ∈ Ass(N)` (associated primes are monotone under submodule inclusion); since
`a ∈ Ann(z) ⊆ 𝔭`, `a` lies in an associated prime.
Mathlib inputs: `mem_associatedPrimes_iff`/`associatedPrimes`, `IsSMulRegular`,
the `R/Ann` description of cyclic submodules. -/
theorem isSMulRegular_iff_forall_notMem_associatedPrimes {R : Type u} [CommRing R]
    [IsNoetherianRing R] {N : Type u} [AddCommGroup N] [Module R N] (a : R) :
    IsSMulRegular N a ↔ ∀ p ∈ associatedPrimes R N, a ∉ p := by
  constructor
  · -- (⇒) if `a` is regular it lies in no associated prime
    intro hreg p ⟨hprime, x, hx⟩ ha
    rw [hx, Ideal.mem_radical_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hn
    have hxne : x ≠ 0 := by
      intro hx0
      apply hprime.ne_top
      rw [hx, hx0, Submodule.colon_singleton_zero, Ideal.radical_eq_top]
    exact hxne (hreg.pow n (hn.trans (smul_zero _).symm))
  · -- (⇐) contrapositive: if `a` is not regular it lies in some associated prime
    rw [← not_imp_not]
    intro hnreg
    push Not
    rw [IsSMulRegular, Function.not_injective_iff] at hnreg
    obtain ⟨x, y, hxy, hne⟩ := hnreg
    set z : N := x - y with hz
    have hzne : z ≠ 0 := sub_ne_zero.mpr hne
    have haz : a • z = 0 := by rw [hz, smul_sub, hxy, sub_self]
    set S : Submodule R N := Submodule.span R {z} with hS
    have hSne : S ≠ ⊥ := fun h => hzne (Submodule.span_singleton_eq_bot.mp h)
    have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hSne
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R S
    refine ⟨p, associatedPrimes.subset_of_injective (Submodule.injective_subtype S) hp, ?_⟩
    obtain ⟨hprime, w, hw⟩ := hp
    rw [hw]
    apply Ideal.le_radical
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp w.property
    apply Subtype.ext
    simp only [Submodule.coe_smul, ZeroMemClass.coe_zero]
    rw [← hr, smul_smul, mul_comm, ← smul_smul, haz, smul_zero]

end
