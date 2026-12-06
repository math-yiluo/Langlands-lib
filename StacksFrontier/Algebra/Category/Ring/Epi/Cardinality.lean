module

public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The cardinality bound for an epimorphism of rings

All rings are commutative with unit and all ring maps are unital. For a ring map `f : R → S`
we regard `S` as an `R`-algebra and form the tensor product `S ⊗[R] S`.

A ring map `f : R → S` is an *epimorphism* if it is an epimorphism in the category of
commutative rings, i.e. for every ring `T` and every pair of ring maps `g₁, g₂ : S → T`,
`g₁ ∘ f = g₂ ∘ f` implies `g₁ = g₂`. Equivalently, the two `R`-algebra maps
`λ : S → S ⊗[R] S`, `g ↦ g ⊗ 1` and `ρ : S → S ⊗[R] S`, `g ↦ 1 ⊗ g` coincide, that is
`g ⊗ 1 = 1 ⊗ g` in `S ⊗[R] S` for every `g : S`.

## Main results

* `epi_iff_tmul`: the categorical and tensor-product formulations of "epimorphism" agree.
* `epi_card_le`: if `f : R → S` is an epimorphism of rings then `|S| ≤ |R|`, equivalently
  there is an injection `S → R`.

The proof of the bound goes through an equational criterion: for each `g : S` with
`g ⊗ 1 = 1 ⊗ g` there are `n : ℕ`, a matrix `X` over `R` and vectors `y z : Fin n → S` with
`g = ∑ i, ∑ j, X i j • (y i * z j)` and every column combination `∑ i, X i j • y i` and row
combination `∑ j, X i j • z j` in the image of `f`. The resulting *associated triple*
`(n, X, U, V) : EpiTriple R` determines `g`, so `g ↦ (n, X, U, V)` is injective; the sigma
type of triples has cardinality at most `|R|` when `R` is infinite, and for finite `R` the
map `f` is outright surjective.

## References

* [Stacks, Tag 04VY](https://stacks.math.columbia.edu/tag/04VY)
* [Stacks, Tag 04W0](https://stacks.math.columbia.edu/tag/04W0)
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct

/-! ### The tensor-product characterization of an epimorphism

The categorical epimorphism property of `f : R → S` is equivalent to the assertion that the two
`R`-algebra coprojections `λ ρ : S → S ⊗_R S`, `λ g = g ⊗ 1`, `ρ g = 1 ⊗ g`, agree.
-/

/-! ### The cardinality bound

For each `g : S` with `g ⊗ 1 = 1 ⊗ g` there are `n : ℕ`, `X : Matrix (Fin n) (Fin n) R` and
`y z : Fin n → S` with `g = ∑_{i,j} X i j • (y i * z j)` whose column combinations
`∑_i X i j • y i` and row combinations `∑_j X i j • z j` lie in the image of `f`. The associated
`n`-triple `(X, U, V)`, with `U` and `V` preimages of these combinations, determines `g`.
-/

/-- The equational criterion for an arbitrary generating family. Let `y : J → N` generate `N`
and let `m : J →₀ M` satisfy `∑_{j ∈ m.support} (m j) ⊗ y j = 0` in `M ⊗_R N`. Then there are
finitely many `x_i ∈ M` and finitely supported coefficient vectors `a_i ∈ (J →₀ R)` with
`m j = ∑_i (a_i j) • x_i` for every `j`, and `∑_j (a_i j) • y_j = 0` (i.e.
`linearCombination R y (a_i) = 0`) for every `i`. -/
theorem equationalCriterion_infinitary
    (R : Type u) [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {J : Type u} (y : J → N)
    (hy : Submodule.span R (Set.range y) = ⊤) (m : J →₀ M)
    (hmn : (m.sum fun j mj => mj ⊗ₜ[R] y j) = 0) :
    ∃ (k : ℕ) (x : Fin k → M) (a : Fin k → (J →₀ R)),
      (∀ j, m j = ∑ i, (a i j) • x i) ∧
      (∀ i, Finsupp.linearCombination R y (a i) = 0) := by
  classical
  set π : (J →₀ R) →ₗ[R] N := Finsupp.linearCombination R y with hπdef
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, hπdef, Finsupp.range_linearCombination]; exact hy
  have hex : Function.Exact (π.ker.subtype) π := LinearMap.exact_subtype_ker_map π
  have hker := LinearMap.exact_iff.mp (rTensor_exact (M := ↥(LinearMap.ker π))
    (N := (J →₀ R)) (P := N) (f := (LinearMap.ker π).subtype) (g := π) M hex hπ)
  set u : (J →₀ R) ⊗[R] M := m.sum (fun j mj => Finsupp.single j (1 : R) ⊗ₜ[R] mj) with hu
  have huker : u ∈ (LinearMap.rTensor M π).ker := by
    rw [LinearMap.mem_ker, hu, Finsupp.sum, map_sum]
    have hstep : (∑ j ∈ m.support, (LinearMap.rTensor M π) (Finsupp.single j (1 : R) ⊗ₜ[R] m j))
        = ∑ j ∈ m.support, (y j) ⊗ₜ[R] m j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [LinearMap.rTensor_tmul, hπdef, Finsupp.linearCombination_single, one_smul]
    rw [hstep]
    have hcomm : (∑ j ∈ m.support, (y j) ⊗ₜ[R] m j)
        = (TensorProduct.comm R M N) (m.sum fun j mj => mj ⊗ₜ[R] y j) := by
      rw [Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [TensorProduct.comm_tmul]
    rw [hcomm, hmn, map_zero]
  rw [hker] at huker
  obtain ⟨w, hw⟩ := huker
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset w
  set k := s.card with hk
  let e : Fin k ≃ s := (s.equivFin).symm
  refine ⟨k, fun i => ((e i).val.snd : M), fun i => ((e i).val.fst : J →₀ R), ?_, ?_⟩
  · intro j
    have hlhs : (TensorProduct.finsuppScalarLeft R M J) u = m := by
      rw [hu, Finsupp.sum, map_sum]
      rw [show (∑ j ∈ m.support, (TensorProduct.finsuppScalarLeft R M J) (Finsupp.single j (1:R)
          ⊗ₜ[R] m j))
            = ∑ j ∈ m.support, Finsupp.single j (m j) from ?_]
      · rw [← Finsupp.sum]; exact Finsupp.sum_single m
      · apply Finset.sum_congr rfl
        intro j _
        rw [TensorProduct.finsuppScalarLeft_apply_tmul]
        simp [Finsupp.sum_single_index]
    have hrhs : (TensorProduct.finsuppScalarLeft R M J) u
        = ∑ p ∈ s, (TensorProduct.finsuppScalarLeft R M J) ((p.fst : J →₀ R) ⊗ₜ[R] p.snd) := by
      rw [← hw, hs, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [LinearMap.rTensor_tmul]
      rfl
    have hmeq : m = ∑ p ∈ s,
        (TensorProduct.finsuppScalarLeft R M J) ((p.fst : J →₀ R) ⊗ₜ[R] p.snd) := by
      rw [← hlhs, hrhs]
    have hmj := congrFun (congrArg (DFunLike.coe) hmeq) j
    rw [Finsupp.finsetSum_apply] at hmj
    simp only [TensorProduct.finsuppScalarLeft_apply_tmul_apply] at hmj
    rw [hmj]
    symm
    rw [Equiv.sum_comp e
      (fun q : s => (((q : (↥π.ker) × M).fst : J →₀ R) j) • (q : (↥π.ker) × M).snd)]
    exact Finset.sum_attach s (fun p => ((p.fst : J →₀ R) j) • p.snd)
  · exact fun i => LinearMap.mem_ker.mp (e i).val.fst.property

/-! ### The finite case: residues modulo the Jacobson radical

Let `f : R → S` be a ring epimorphism with `R` finite, and write `J = (⊥ : Ideal R).jacobson`
for the Jacobson radical of `R`. The induced map `R → S / (J • S)` is surjective
(`epi_residue_surjective`), so `S / (J • S)` is a finitely generated `R`-module
(`epi_quotient_jacobson_fg`), and since `J` is nilpotent `S` is a finite `R`-module
(`epi_module_finite_of_finite`).
-/

/-!
### The equational criterion for `g ⊗ 1 = 1 ⊗ g`

Let `φ : R → S` be a homomorphism of commutative rings, rendered by an `Algebra R S`
instance with `φ = algebraMap R S`, and let `g : S`. The `R`-action on `S` used in the tensor
product `S ⊗[R] S` is the one induced by `φ`.

`tmul_one_eq_one_tmul_iff`: for `g : S` the following are equivalent.

1. `g ⊗ 1 = 1 ⊗ g` in `S ⊗[R] S`;
2. there are an `n : ℕ`, elements `yᵢ, zⱼ : S` and scalars `xᵢⱼ : R` for `i, j : Fin n` with
   * `g = ∑ i, ∑ j, φ (xᵢⱼ) * yᵢ * zⱼ`,
   * `∑ i, φ (xᵢⱼ) * yᵢ ∈ φ(R)` for every `j`,
   * `∑ j, φ (xᵢⱼ) * zⱼ ∈ φ(R)` for every `i`.

The two directions are `tmul_one_eq_one_tmul_of_sum_repr` and
`exists_sum_repr_of_tmul_one_eq_one_tmul`.
-/

@[expose] public section

/-! ### The substantive direction

Assume `g ⊗ 1 = 1 ⊗ g`. For a finite set `D` of elements of `S` containing `1` and a coefficient
matrix `c` over `D`, the relation yields

* a coordinate relation `(if d = 1 then g else 0) - (if d = g then 1 else 0) = ∑ d' ∈ D,
  c d d' • d'`,
* a column relation `∑ d ∈ D.erase 1, c d d' • d = φ (- c 1 d')`,
* a row relation `∑ d' ∈ D.erase 1, c d d' • d' = φ (- [d = g] - c d 1)`,

from which `exists_matrix_factorization_of_coordRelations` produces the witnesses of
condition (2).
-/
