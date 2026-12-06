module

public import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import StacksFrontier.RingTheory.CohenMacaulay.Defs
public import StacksFrontier.RingTheory.CohenMacaulay.Module.DimensionDrop
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria
public import StacksFrontier.RingTheory.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extending a dimension-dropping family to a maximal regular sequence

Throughout, `R` is a Noetherian local ring with maximal ideal `m` and `M` is a finite, i.e.
finitely generated, `R`-module. We write `Supp M` for the support of `M` as a closed subset of
`Spec R` and `dim (Supp M)` for its Krull dimension as a topological space.

## Main result

Let `M` be a Cohen-Macaulay `R`-module whose support has dimension `d = dim (Supp M)` and let
`g₁, …, g_c ∈ m` satisfy `dim (Supp (M / (g₁, …, g_c) M)) = d - c`. Then `g₁, …, g_c` is an
`M`-regular sequence, and it extends to a maximal `M`-regular sequence: there are
`g_{c+1}, …, g_d ∈ m` such that `g₁, …, g_d` is a maximal `M`-regular sequence, of length
`d = depth M`. This is Stacks Proposition 10.103.4, tag 00N6.

## Conventions

* An element `g ∈ R` is a *nonzerodivisor* on `M`, equivalently `M`-*regular*, if
  `g • (-) : M → M` is injective; in Mathlib, `IsSMulRegular M g`.
* An `M`-*regular sequence* is a sequence `g₁, …, g_c` such that each `g_{i+1}` is a
  nonzerodivisor on `M / (g₁, …, gᵢ) M` and `(g₁, …, g_c) M ≠ M`; in Mathlib,
  `RingTheory.Sequence.IsRegular M gs`, which packages the nonzerodivisor conditions
  (`regular_mod_prev`) together with the proper-submodule condition
  `⊤ ≠ Ideal.ofList gs • ⊤` (`top_ne_smul`).
* `Module.depthSup R m M` is the supremum of the lengths of `M`-regular sequences with all entries
  in `m`.
* `dim (Supp M)` is `Module.supportDim R M = Order.krullDim (Module.support R M)`, the Krull
  dimension of the support as a subspace of `Spec R`. For `M = 0` this is `⊥ = -∞`, so the
  hypothesis `dim (Supp M) = d` with `d : ℕ` forces `M ≠ 0`; this is also reflected by the
  `[Nontrivial M]` assumption.
* The quotient `M / (g₁, …, g_c) M` is `M ⧸ (Ideal.ofList gs • ⊤)`, where
  `Ideal.ofList gs = (g₁, …, g_c)`.
* `d - c` is truncated natural subtraction. The mathematical hypothesis
  `dim (Supp (M / (g₁, …, g_c) M)) = d - c` forces `c ≤ d`, since dimensions here are
  nonnegative integers, so `hcd : c ≤ d` is included explicitly and `(d - c : ℕ)` faithfully
  represents the intended difference.

Cited antecedents available in Mathlib: Stacks 00KW is
`ringKrullDim_le_ringKrullDim_quotSMulTop_succ`, Stacks 00DS is `Ideal.subset_union_prime`
(prime avoidance), and Stacks 00LJ is `IsLocalRing.isRegular_of_perm`.

## Further contents

After the proof of Stacks 00N6 this file contains the basic API of `IsCohenMacaulayModule`
(Stacks 00N3, 00N5, 0C6G, 0BUS, 00NF, 0AAH) and the invariance of Cohen-Macaulayness under
restriction of scalars along a surjection of Noetherian local rings (Stacks 0AAD); each of these
has its own section docstring below.
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

open scoped Pointwise in
/-- **Existence of a dimension-dropping regular element (system-of-parameters step).**
For a CM module `N` of positive support dimension `e`, there is `g ∈ m`, regular on `N`,
with `supportDim(QuotSMulTop g N) = e - 1`. The element is produced by prime avoidance
over the (finitely many) associated primes of `N`. -/
theorem exists_mem_maximalIdeal_dimDrop
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N]
    (hCM : IsCohenMacaulay R N)
    (e : ℕ) (he : Module.supportDim R N = (e : WithBot ℕ∞)) (hpos : 1 ≤ e) :
    ∃ g ∈ maximalIdeal R, IsSMulRegular N g ∧
      Module.supportDim R (QuotSMulTop g N) = ((e - 1 : ℕ) : WithBot ℕ∞) := by
  have hne : ∀ p ∈ associatedPrimes R N, ¬ maximalIdeal R ≤ p := fun _ hp =>
    not_maximalIdeal_le_of_mem_associatedPrimes_of_isCohenMacaulay hCM he hpos hp
  have hne_min : ∀ p ∈ (Module.annihilator R N).minimalPrimes, ¬ maximalIdeal R ≤ p :=
    fun _ hp => not_maximalIdeal_le_of_mem_minimalPrimes_annihilator he hpos hp
  -- Prime avoidance over `Ass(N) ∪ minimalPrimes(Ann N)`: pick `g ∈ m` outside all of them.
  have hfin : (associatedPrimes R N).Finite := associatedPrimes.finite R N
  have hfinm : (Module.annihilator R N).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R _
  set s : Finset (Ideal R) := hfin.toFinset ∪ hfinm.toFinset with hs
  have hmem_s : ∀ p, p ∈ s ↔ p ∈ associatedPrimes R N ∨ p ∈ (Module.annihilator R
      N).minimalPrimes := by
    intro p
    rw [hs, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  have hprime_s : ∀ p ∈ s, p.IsPrime := by
    intro p hp
    rcases (hmem_s p).mp hp with h | h
    · exact h.isPrime
    · exact h.isPrime
  -- not contained in the union
  have hnsub : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ (s : Set (Ideal R)), (p : Set R) := by
    rw [Ideal.subset_union_prime (maximalIdeal R) (maximalIdeal R)
      (fun p hp _ _ => hprime_s p hp)]
    rintro ⟨p, hps, hple⟩
    rcases (hmem_s p).mp hps with h | h
    · exact hne p h hple
    · exact hne_min p h hple
  -- extract the avoiding element
  rw [Set.not_subset] at hnsub
  obtain ⟨g, hgm, hgnotin⟩ := hnsub
  simp only [Set.mem_iUnion, not_exists, Finset.mem_coe] at hgnotin
  have hgm' : g ∈ maximalIdeal R := hgm
  -- `g` avoids all associated primes and all minimal primes of `Ann N`.
  have hgnotin_ass : ∀ p ∈ associatedPrimes R N, g ∉ p := fun p hp =>
    hgnotin p ((hmem_s p).mpr (Or.inl hp))
  have hgmin : ∀ p ∈ (Module.annihilator R N).minimalPrimes, g ∉ p := fun p hp =>
    hgnotin p ((hmem_s p).mpr (Or.inr hp))
  -- `g` is regular on `N`: it avoids every associated prime.
  have hgreg : IsSMulRegular N g := by
    have hkey := biUnion_associatedPrimes_eq_compl_regular R N
    by_contra hng
    have hmemc : g ∈ ({r | IsSMulRegular N r}ᶜ) := hng
    rw [← hkey] at hmemc
    simp only [Set.mem_iUnion] at hmemc
    obtain ⟨p, hp, hgp⟩ := hmemc
    exact hgnotin_ass p hp hgp
  -- The dimension drops by exactly one.
  refine ⟨g, hgm', hgreg, ?_⟩
  exact supportDim_quotSMulTop_eq_sub_one_of_le he hpos hgm'
    (supportDim_quotSMulTop_le_of_avoid_minimalPrimes g e he hpos hgmin)

/-- Quotienting by the empty list of elements does not change the module. -/
private theorem quotOfList_nil_nonempty_linearEquiv
    {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] :
    Nonempty ((N ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R N))) ≃ₗ[R] N) := by
  rw [Ideal.ofList_nil, Submodule.bot_smul]
  exact ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩

open scoped Pointwise in
/-- **Inner extension lemma (system of parameters for a CM module).**
A CM module `N` of support dimension `k` admits a list `es` of length `k`, with entries in
`m`, cutting the support dimension all the way down to `0`. -/
theorem cm_exists_dimDrop_list
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (k : ℕ) :
    ∀ {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N],
      IsCohenMacaulay R N → Module.supportDim R N = (k : WithBot ℕ∞) →
      ∃ es : List R, es.length = k ∧ (∀ g ∈ es, g ∈ maximalIdeal R) ∧
        Module.supportDim R (N ⧸ (Ideal.ofList es • (⊤ : Submodule R N))) = (0 : WithBot ℕ∞) := by
  induction k with
  | zero =>
    intro N _ _ _ _ hCM hdim
    refine ⟨[], rfl, by simp, ?_⟩
    obtain ⟨heq⟩ := quotOfList_nil_nonempty_linearEquiv (R := R) (N := N)
    rw [Module.supportDim_eq_of_equiv heq, hdim]; simp
  | succ k ih =>
    intro N _ _ _ _ hCM hdim
    have hpos : 1 ≤ k + 1 := by omega
    have he : Module.supportDim R N = ((k + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim
    obtain ⟨g, hgm, hgreg, hgdrop⟩ :=
      exists_mem_maximalIdeal_dimDrop hCM (k + 1) he hpos
    have hgdrop' : Module.supportDim R (QuotSMulTop g N) = (k : WithBot ℕ∞) := by
      rw [hgdrop]; norm_num
    have : Nontrivial (QuotSMulTop g N) :=
      nontrivial_quotSMulTop_of_mem_maximalIdeal N hgm
    have hCMQ : IsCohenMacaulay R (QuotSMulTop g N) :=
      cohenMacaulay_quotSMulTop_of_dimDrop hCM (k + 1) he hpos g hgm hgdrop
    obtain ⟨es', hlen', hmem', hdrop'⟩ := ih hCMQ hgdrop'
    refine ⟨g :: es', by simp [hlen'], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hgm
      · exact hmem' x h
    · rw [← quotOfList_cons_supportDim_eq g es']
      exact hdrop'

-- Main Statement(s)

end

/-!
# Cohen-Macaulay modules

This file develops Stacks project section 10.103 (`00N2`), *Cohen-Macaulay modules*.

Throughout the local part, `R` is a Noetherian local ring with maximal ideal `m` and `M` is a
finite (i.e. finitely generated) `R`-module. We write `Supp M` for `Module.support R M`,
`dim (Supp M)` for `Module.supportDim R M = krullDim (Supp M)`, and `depth M` for
`Module.depthSup R m M`.

## Definitions

The defining notion of the section, Stacks `00N3` (`M` is Cohen-Macaulay if
`dim (Supp M) = depth M`), is `IsCohenMacaulayModule`, from
`StacksFrontier.RingTheory.CohenMacaulay.Defs` (with `Module.depthSup` from
`StacksFrontier.RingTheory.Depth.Defs.Defs`).

* `IsMaximalCohenMacaulayModule` : the equation `depthSup M = dim R`, which is Stacks `00NF`
  (`Module.IsMaximalCohenMacaulay`) for `M ≠ 0`
  (`isMaximalCohenMacaulayModule_iff_isMaximalCohenMacaulay`) but differs from it at `M = 0`.
* `IsLocallyCohenMacaulayModule` : Stacks `0AAH`, the notion for a Noetherian ring that need not
  be local: `M_p` is a Cohen-Macaulay `R_p`-module for every prime `p` in `Supp M`. The source
  says "for all primes"; see the declaration's docstring for why that wording is an erratum.

## Main results

* `isCohenMacaulayModule_iff_supportDim_eq_depth` and `IsCohenMacaulayModule.supportDim_eq_depth`
  : the `dim (Supp M) = depth M` orientation of the definition, together with
  `IsCohenMacaulayModule.nontrivial` and the bridge `IsCohenMacaulayModule.isCohenMacaulay` to
  the local-ring spelling `IsCohenMacaulay` of Stacks Tag 00N6, which carries `[Nontrivial M]`
  as an instance hypothesis.
* `depthSup_le_supportDim` : `depthSup M ≤ dim (Supp M)` for a Noetherian local ring, the
  `Module.depthSup` reading of Stacks `00LK`. The `Module.depth` reading, in full generality,
  is `Module.depth_le_supportDim` in `StacksFrontier.RingTheory.Depth.Dimension`.
* `isSMulRegular_and_isCohenMacaulayModule_quotSMulTop_of_supportDim_drop` : Stacks `00N5`.
* `isCohenMacaulayModule_iff_isCohenMacaulayModule_quotSMulTop` : Stacks `0C6G`.
* `coheight_eq_supportDim_of_mem_associatedPrimes_of_isCohenMacaulayModule` : Stacks `0BUS`.

## Implementation notes

* `dim (Supp M ∩ V(g))` of the Stacks text is rendered as `Module.supportDim R (QuotSMulTop g M)`.
  These agree because `Supp (M/gM) = Supp M ∩ V(g)` for finite `M` (`Module.support_quotSMulTop`),
  and the quotient form is the one all the ambient draft lemmas are stated in.
* `dim (R/p)` of the Stacks text is rendered as `Order.coheight p` in `PrimeSpectrum R`.
* Support dimensions live in `WithBot ℕ∞` and depths in `ℕ∞`. Because every finite module over
  a Noetherian local ring has finite support dimension and depth, the arguments below extract
  natural numbers (via `exists_supportDim_eq_natCast` and `depth_ne_top`) before doing arithmetic,
  which avoids reasoning about `⊥` and `⊤`.

## References

Stacks project, tags `00N3`, `00N5`, `0C6G`, `0BUS`, `00NF`, `0AAH`.
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

section Local

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Local

end

/-!
# Cohen-Macaulayness is insensitive to restriction of scalars along a surjection

Let `φ : R → S` be a surjective homomorphism of Noetherian local rings and let `N` be a finite
`S`-module. Then `N` is Cohen-Macaulay as an `S`-module if and only if it is Cohen-Macaulay as
an `R`-module via restriction of scalars along `φ`. This is Stacks Lemma 10.103.6, tag 0AAD,
from the section "Cohen-Macaulay modules".

All rings are commutative with `1`. A *Noetherian local ring* `(R, 𝔪)` is a Noetherian ring
with a unique maximal ideal `𝔪`. If `φ : R → S` is a ring homomorphism and `N` an `S`-module,
then `N` becomes an `R`-module by *restriction of scalars*, `a • n := φ a • n`, which in Lean
is `Module.compHom N φ`.

## Conventions

* A sequence `f₁, …, f_r ∈ R` is *`M`-regular* if each `fᵢ` is a nonzerodivisor on
  `M / (f₁, …, f_{i-1}) M` and `M / (f₁, …, f_r) M ≠ 0` (Stacks tag 00LF).
* For an ideal `I` and a finite module `M`, the `I`-*depth* `depth_I M ∈ ℕ∞` is the supremum
  of the lengths of `M`-regular sequences contained in `I`, with `depth_I M = ∞` when
  `I M = M` (tag 00LI); in Lean, `Module.depthSup R I M`. Over a local ring the depth of `M` is
  `depth_𝔪 M`.
* `Supp M = {𝔭 | M_𝔭 ≠ 0} ⊆ Spec R` is `Module.support R M`.
* For `Z ⊆ Spec R`, `dim Z` is the supremum of the lengths of chains of primes in `Z`, with
  `dim ∅ = -∞`; in Lean it is `Order.krullDim` on the subtype `↑(Module.support R M)`, valued
  in `WithBot ℕ∞`.
* A finite module `M` over a Noetherian local ring `R` is *Cohen-Macaulay* if
  `dim (Supp M) = depth M` (tag 00N3).

## Implementation notes

`Order.krullDim (Module.support R M)` lives in `WithBot ℕ∞` while `Module.depthSup R I M` lives
in `ℕ∞`, so the depth is coerced into `WithBot ℕ∞` for the comparison. Under that coercion the
zero module has support of dimension `⊥ = -∞` and depth `⊤ = ∞`, hence is not Cohen-Macaulay;
the convention is applied identically on the `R`- and `S`-sides, so the biconditional below is
unaffected by the treatment of the zero module.
-/

@[expose] public section

section RestrictScalars

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

end RestrictScalars

/-- A field is a maximal Cohen-Macaulay module over itself: its maximal ideal is `⊥`, so both
the depth and the Krull dimension are `0`. -/
theorem isMaximalCohenMacaulay_self_of_isField (A : Type*) [CommRing A] [IsLocalRing A]
    (h : IsField A) : Module.IsMaximalCohenMacaulay A A := by
  rw [Module.IsMaximalCohenMacaulay, IsLocalRing.isField_iff_maximalIdeal_eq.mp h,
    Module.depth_bot_eq_zero A, ringKrullDim_eq_zero_of_isField h]
  rfl

end
