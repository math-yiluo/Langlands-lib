module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Glueing functions

Let `R` be a commutative ring and let `f 1, ..., f n ∈ R` generate the unit ideal of `R`, that is,
`Ideal.span (Set.range f) = ⊤`. For each `i`, `R_{f_i}` denotes `Localization.Away (f i)`, and for
each pair `(i, j)`, `R_{f_i f_j}` denotes `Localization.Away (f i * f j)`. The sequence

  `0 → R --α--> ∏_i R_{f_i} --β--> ∏_{(i,j)} R_{f_i f_j}`

is exact, i.e. `α` is injective and `ker β = im α`. For an `R`-module `M`, the map
`Λ : M → ∏_i M_{f_i}`, `m ↦ (m/1, ..., m/1)`, is injective if and only if the map
`Φ : M → ∏_i M`, `m ↦ (f_1 m, ..., f_n m)`, is injective.

## Main definitions

* `alphaLin`: the map `α : R → ∏_i R_{f_i}`, sending `x` to the tuple whose `i`-th component is
  the image of `x` in `R_{f_i}`.
* `betaLin`: the map `β : ∏_i R_{f_i} → ∏_{(i,j)} R_{f_i f_j}`, indexed by all ordered pairs
  `(i, j)`, whose `(i, j)`-component on `s = (s_i)` is the image of `s_i` in `R_{f_i f_j}` minus
  the image of `s_j` in `R_{f_i f_j}`.
* `alphaPair` and `betaPair`: the maps `R → R_a × R_b → R_{ab}` of the two-element case.
* `bigLambda` and `bigPhi`: the maps `Λ` and `Φ`.

## Main results

* `alphaLin_injective` and `ker_betaLin_eq_range_alphaLin`: exactness of
  `0 → R → ∏_i R_{f_i} → ∏_{(i,j)} R_{f_i f_j}`.
* `alphaPair_injective` and `ker_betaPair_eq_range_alphaPair`: exactness of
  `0 → R → R_a × R_b → R_{ab}` when `a` and `b` generate the unit ideal.
* `bigLambda_injective_iff_bigPhi_injective`: `Λ` is injective if and only if `Φ` is.

## References

* [Stacks Project, Tag 00EJ](https://stacks.math.columbia.edu/tag/00EJ)
* [Stacks Project, Tag 0565](https://stacks.math.columbia.edu/tag/0565)
-/

@[expose] public section

variable (R : Type*) [CommRing R] (n : ℕ) (f : Fin n → R)

/-! ### The two-element case, in product form -/

variable {R}

variable (R)

/-! ### Localizations of a module away from the elements `f i` -/

@[expose] public section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `Φ : M → ∏_{i} M`, `Φ(m) = (f_1 m, ..., f_n m)`. -/
def bigPhi (n : ℕ) (f : Fin n → R) : M →ₗ[R] (Fin n → M) :=
  LinearMap.pi (fun i => (f i) • LinearMap.id)

/-- `bigPhi` is injective iff no nonzero element of `M` is annihilated by all the `f i`. -/
theorem bigPhi_injective_iff_commonAnnihilator
    (n : ℕ) (f : Fin n → R) :
    Function.Injective (bigPhi (M := M) n f) ↔
      (∀ m : M, (∀ i, (f i) • m = (0 : M)) → m = 0) := by
  simp [injective_iff_map_eq_zero, funext_iff, bigPhi]
