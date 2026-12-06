module

public import StacksFrontier.Algebra.Module.LocalizedEquiv
public import StacksFrontier.RingTheory.Depth.UnqualifiedDepth
public import StacksFrontier.RingTheory.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.Depth.Defs
public import StacksFrontier.RingTheory.Depth.Localization
public import StacksFrontier.RingTheory.Depth.ShortExact
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Basic
public import StacksFrontier.RingTheory.Serre.Criterion
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.Topology.Dimension.Krull

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

universe u v w x

/-!
# Reflexive modules

A module is *reflexive* when the canonical evaluation map into its double dual, the *reflexive
hull*, is an isomorphism. This file develops the theory of reflexive modules over Noetherian
domains: the comparison with torsion-freeness, the characterisation by short exact sequences with
finite free middle term, stability under `Hom` and under flat base change, the local criteria in
terms of depth and associated primes, the description over a normal domain by Serre's condition
`(S₂)` and as an intersection of height-one localisations, and a counterexample showing that a
finite reflexive `(S₂)` module can live over a ring which is not itself `(S₂)`.

## Main results

* `isTorsionFree_of_isReflexive_and_dualEval_isTorsion_and_injective_iff`: over a domain a
  reflexive module is torsion-free, and for a finite module the kernel and cokernel of the
  evaluation map are torsion while the evaluation map is injective exactly when the module is
  torsion-free.
* `isReflexive_of_exact_of_isReflexive_of_isTorsionFree`: reflexivity descends to the kernel of a
  map from a reflexive module to a torsion-free module.
* `isReflexive_iff_exists_finFree_shortExact`: a finite module over a Noetherian domain is
  reflexive exactly when it is the kernel of a surjection from a finite free module onto a
  torsion-free module.
* `isReflexive_linearMap`, `isReflexive_baseChange_of_flat`: reflexivity is inherited by modules
  of linear maps and is stable under flat base change.
* `one_le_depth_and_two_le_depth_linearMap`, `propertySk_linearMap_one_two_and_isTorsionFree`,
  `depth_localized_ge_two_and_propertyS2_of_isReflexive`: the depth and Serre-condition
  properties of `Hom` modules and of reflexive modules.
* `bijective_of_bijective_localized_or_depth_two_and_notMem_associatedPrimes`,
  `bijective_of_bijective_localized_or_depth_two_of_isTorsionFree`,
  `isReflexive_iff_localized_isReflexive_or_depth_two`: the local criteria.
* `isReflexive_isTorsionFree_propertyS2_intersection_tfae`,
  `reflexiveHull_eq_iInf_localization_mod_torsion`, `integralClosure_isReflexive`: the theory over
  a Noetherian normal domain.
* `mvPolynomial_adjoin_reflexive_propertyS2_module_not_propertyS2`: the example of Stacks 0EBB.

## References

* [Stacks Project, Tag 0AUZ](https://stacks.math.columbia.edu/tag/0AUZ)
* [Stacks Project, Tag 0AV0](https://stacks.math.columbia.edu/tag/0AV0)
* [Stacks Project, Tag 0AV2](https://stacks.math.columbia.edu/tag/0AV2)
* [Stacks Project, Tag 0AV3](https://stacks.math.columbia.edu/tag/0AV3)
* [Stacks Project, Tag 0AV4](https://stacks.math.columbia.edu/tag/0AV4)
* [Stacks Project, Tag 0AV5](https://stacks.math.columbia.edu/tag/0AV5)
* [Stacks Project, Tag 0AV6](https://stacks.math.columbia.edu/tag/0AV6)
* [Stacks Project, Tag 0AV8](https://stacks.math.columbia.edu/tag/0AV8)
* [Stacks Project, Tag 0AV9](https://stacks.math.columbia.edu/tag/0AV9)
* [Stacks Project, Tag 0AVA](https://stacks.math.columbia.edu/tag/0AVA)
* [Stacks Project, Tag 0AVB](https://stacks.math.columbia.edu/tag/0AVB)
* [Stacks Project, Tag 0AVC](https://stacks.math.columbia.edu/tag/0AVC)
* [Stacks Project, Tag 0B36](https://stacks.math.columbia.edu/tag/0B36)
* [Stacks Project, Tag 0BM4](https://stacks.math.columbia.edu/tag/0BM4)
* [Stacks Project, Tag 0EB8](https://stacks.math.columbia.edu/tag/0EB8)
* [Stacks Project, Tag 0EB9](https://stacks.math.columbia.edu/tag/0EB9)
* [Stacks Project, Tag 0EBA](https://stacks.math.columbia.edu/tag/0EBA)
* [Stacks Project, Tag 0EBB](https://stacks.math.columbia.edu/tag/0EBB)
-/

/-! ### The reflexive hull -/

/-! ### Shared helpers

The lemmas of this section are used by several of the results below; each of them is recorded once
here rather than once per result. -/

/-- A regular sequence inside the maximal ideal gives a lower bound on the depth. -/
private lemma length_le_moduleDepth {R X : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup X] [Module R X] {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R)
    (hreg : RingTheory.Sequence.IsRegular X rs) :
    (rs.length : ℕ∞) ≤ moduleDepth R X := by
  unfold moduleDepth
  exact le_iSup_of_le rs (le_iSup_of_le (And.intro hmem hreg) le_rfl)

/-! ### Reflexive and finite modules over a domain

Over a domain a reflexive module is torsion-free, and for a finite module the canonical evaluation
map into the reflexive hull is injective with torsion kernel and cokernel. -/

/-! ### Reflexivity in an exact sequence -/

/-! ### Reflexivity of finite modules, of `Hom` modules and under flat base change -/

/-! ### Surjectivity over a Dedekind domain -/

/-! ### Depth and Serre's conditions for `Hom` modules and reflexive modules -/

/-! ### Detecting isomorphisms by local depth and associated primes -/

/-! ### Reflexive modules over a Noetherian normal domain -/

/-! ### A reflexive `(S₂)` module over a ring which is not `(S₂)`

The subalgebra of `k[x, y]` generated by `1`, `y`, `x²`, `xy` and `x³` is a Noetherian domain
which does not satisfy Serre's condition `(S₂)`, while the ambient polynomial ring is a finite
reflexive `(S₂)` module over it. -/

open scoped Pointwise

/-- A Noetherian normal local domain satisfies the local `(S₂)` inequality. -/
lemma min_two_le_moduleDepth_of_isIntegrallyClosed (A : Type*)
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsIntegrallyClosed A] :
    min (2 : ℕ∞) ((ringKrullDim A).unbotD 0) ≤ moduleDepth A A := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, WithBot.unbotD_coe]
  let m := IsLocalRing.maximalIdeal A
  change min (2 : ℕ∞) m.height ≤ _
  by_cases hm : m = ⊥
  · simp [hm]
  obtain ⟨a, ham, ha0⟩ := (Submodule.ne_bot_iff m).mp hm
  have ha : IsSMulRegular A a := fun b c h => mul_left_cancel₀ ha0 h
  have h₁ : 1 ≤ moduleDepth A A := by
    have hmem : ∀ r ∈ [a], r ∈ m := by simpa using ham
    have hreg : RingTheory.Sequence.IsRegular A [a] :=
      (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr
        ((RingTheory.Sequence.isWeaklyRegular_singleton_iff A a).mpr ha)
    simpa using length_le_moduleDepth hmem hreg
  by_cases hd : m.height ≤ 1
  · exact (min_le_right _ _).trans (hd.trans h₁)
  have havoid : ∀ q ∈ associatedPrimes A (A ⧸ Ideal.span {a}), ¬ m ≤ q := by
    intro q hq hle
    have : q.IsPrime := hq.isPrime
    have hqm : q = m := le_antisymm (IsLocalRing.le_maximalIdeal_of_isPrime q) hle
    have hqh := (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
      (FractionRing A)).1 a ha0 q hq
    exact hd (by rw [← hqm, hqh.2])
  obtain ⟨b, hbm, hb⟩ :=
    (Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le m
      (A ⧸ Ideal.span {a}) (associatedPrimes.finite A _)).mpr havoid
  have heq : a • (⊤ : Submodule A A) = Ideal.span {a} := by
    ext c
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  have hb' : IsSMulRegular (QuotSMulTop a A) b := by
    change IsSMulRegular (A ⧸ a • (⊤ : Submodule A A)) b
    rwa [heq]
  have hmem : ∀ r ∈ [a, b], r ∈ m := by simp_all only [List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_self]
  have hreg : RingTheory.Sequence.IsRegular A [a, b] :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff A a [b]).mpr
        ⟨ha, (RingTheory.Sequence.isWeaklyRegular_singleton_iff (QuotSMulTop a A) b).mpr hb'⟩)
  exact (min_le_left _ _).trans (by simpa using length_le_moduleDepth hmem hreg)

/-! ### Coverage supplied by Mathlib

Mathlib's `Module.IsReflexive` is defined over a commutative semiring and an additive commutative
monoid, which is more general than the source's formulation over a domain; a linear map is an
isomorphism exactly when its underlying function is bijective, so the two agree. -/
