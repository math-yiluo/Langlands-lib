# Isolation of one term in a finite sum of products of independent functions

The module `Langlands.TraceFormula.ProductCharacterIsolation` proves two linear-algebra lemmas
used to isolate one automorphic representation in a finite trace identity, place by place.
They involve no representation theory: the independence of the local characters is a
hypothesis.

## Statements proved

`sum_labelFibre_eq_zero` (one place). Let `K` be a finite type, `κ : K → C` a labelling,
`e : C → X → ℂ` functions attached to the labels, `t : K → ℂ` and `b : K → Y → ℂ`. Assume that
the functions `e γ`, for `γ` in the range of `κ`, are linearly independent over `ℂ`, and that
`∑ k, t k · e (κ k) x · b k y = 0` for all `x : X` and `y : Y`. Then for every `k₀ : K` and
`y : Y`, `∑_{k : κ k = κ k₀} t k · b k y = 0`.

`sum_productLabelFibre_eq_zero` (a finite set of places). Let `K` be a finite type, `W` a type
of places, and at each `p : W` a labelling `κ p : K → C p`, functions `e p γ : X p → ℂ` and
weights `t p : K → ℂ`, with the functions `e p γ`, `γ` in the range of `κ p`, linearly
independent for every `p`. Let `P` be a finite set of places and `a : K → ℂ`. If
`∑ k, a k · ∏_{p ∈ P} t p k · e p (κ p k) (x p) = 0` for every `x : (p : W) → X p`, then for
every `k₀ : K`, `∑ a k · ∏_{p ∈ P} t p k = 0`, the sum over the `k` with `κ p k = κ p k₀` for
all `p ∈ P`.

`sum_centralProductLabelFibre_eq_zero` (a finite set of places and central characters). Let
`K`, `W`, `κ`, `e` and `P` be as in `sum_productLabelFibre_eq_zero`, with all weights `1`. Let
`Z` be a monoid, `ω : K → (Z →* ℂ)` and `a : K → ℂ`. If
`∑ k, a k · ω k z · ∏_{p ∈ P} e p (κ p k) (x p) = 0` for all `z : Z` and all test families `x`,
then for every `k₀ : K`, `∑ a k = 0`, the sum over the `k` with `κ p k = κ p k₀` for all
`p ∈ P` and `ω k = ω k₀`.

`sum_twoFamilyLabelFibre_eq` (two families). Let `K₁`, `K₂` be finite types, `P` a finite set of
places, and at each place `p` labels `θ₁ p k`, `θ₂ p k` in a type `C p`, with functions
`e p γ : X p → ℂ` attached to the labels, such that the functions of the labels that occur in
either family are linearly independent. Let `ω₁ k`, `ω₂ k` be characters of a monoid `Z`, and
`a₁, b₁ : K₁ → ℂ`, `a₂, b₂ : K₂ → ℂ`. If
`∑ k, a₁ k · (ω₁ k z · b₁ k) · ∏_{p ∈ P} e p (θ₁ p k) (x p)` equals
`∑ k, a₂ k · (ω₂ k z · b₂ k) · ∏_{p ∈ P} e p (θ₂ p k) (x p)` for all `z` and all test families
`x`, then for every `k₀ : K₁` the sum of `a₁ k · b₁ k` over the
`k ∈ K₁` with `θ₁ p k = θ₁ p k₀` for all `p ∈ P` and `ω₁ k = ω₁ k₀` equals the sum of
`a₂ k · b₂ k` over the `k ∈ K₂` with `θ₂ p k = θ₁ p k₀` for all `p ∈ P` and `ω₂ k = ω₁ k₀`.

## Implemented proofs

`sum_labelFibre_eq_zero`. Fix `y`. Let `φ = Set.rangeFactorization κ : K → range κ` and
`g γ = ∑_{k : φ k = γ} t k · b k y`. Summing over the fibres of `φ`
(`Finset.sum_fiberwise_of_maps_to`), and using `e (κ k) = e γ` on the fibre of `γ`, the
combination `∑_{γ ∈ image φ} g γ • e γ` is the function `x ↦ ∑ k, t k · e (κ k) x · b k y`,
which is zero. Linear independence (`linearIndependent_iff'`) gives `g (φ k₀) = 0`, and the
fibre `φ k = φ k₀` is the fibre `κ k = κ k₀` (`Subtype.ext_iff`).

`sum_productLabelFibre_eq_zero`. First, every `X p` is nonempty: the function `e p (κ p k₀)`
is a member of a linearly independent family, so it is nonzero (`LinearIndependent.ne_zero`).
Then induct on `P` (`Finset.induction_on`), for all coefficient families `a` at once.

* For `P = ∅` the hypothesis at any test family is `∑ k, a k = 0`, which is the claim.
* For `insert p P` with `p ∉ P`, put `a' k = a k · t p k` if `κ p k = κ p k₀` and `a' k = 0`
  otherwise. Evaluating the hypothesis at `Function.update y p x` separates the factor at `p`,
  because the factors at `q ∈ P` do not see the `p`-component of the test family. The
  one-place lemma, with `b k y = ∏_{q ∈ P} t q k · e q (κ q k) (y q)`, then gives
  `∑ k, a' k · ∏_{q ∈ P} t q k · e q (κ q k) (y q) = 0` for all `y`. The induction hypothesis
  for `a'` is the claim for `insert p P`, after splitting the condition
  (`Finset.forall_mem_insert`) and the product (`Finset.prod_insert`).

`sum_centralProductLabelFibre_eq_zero`. The characters `ω k` are linearly independent as
functions on `Z` (Dedekind's lemma, `linearIndependent_monoidHom`, restricted to the range of
`ω`). The one-place lemma with labels `ω k`, `e ω z = ω z` and
`b k y = ∏_{p ∈ P} e p (κ p k) (y p)` gives
`∑_{k : ω k = ω k₀} a k · ∏_{p ∈ P} e p (κ p k) (y p) = 0` for all `y`. This is the hypothesis
of `sum_productLabelFibre_eq_zero` for the coefficients `a' k = a k` if `ω k = ω k₀` and
`a' k = 0` otherwise, with weights `1`; its conclusion is the claim.

`sum_twoFamilyLabelFibre_eq`. Apply `sum_centralProductLabelFibre_eq_zero` to the disjoint union
`K₁ ⊕ K₂`. The labels at `p` are `Sum.elim (θ₁ p) (θ₂ p)`, with the same functions `e p`. The characters are `Sum.elim ω₁ ω₂`. The coefficients are `a₁ k · b₁ k` on `K₁` and
`-(a₂ k · b₂ k)` on `K₂`. The hypothesis is the difference of the two sides of `hsum`, after
splitting the sum over the disjoint union (`Fintype.sum_sum_type`). The conclusion, split in the
same way, is the difference of the two fibre sums.

## Use

At a finite place where the test function is arbitrary, the labels are the distribution
characters of the local components and `e p γ` evaluates the character `γ` on a test function.
Distinct characters of irreducible admissible representations are linearly independent by
`Langlands.Character.finiteFamilyLinearIndependence` (Bernstein–Zelevinsky 1976,
Proposition 2.19), and two such representations have the same character exactly when they
are equivalent. At a place where only the central translates of one fixed test function are
allowed, the labels are the central characters, `e p ω` is the function `z ↦ ω z`, and `t p k`
is the trace of the fixed test function; distinct characters of a group are linearly
independent by Dedekind's lemma.
