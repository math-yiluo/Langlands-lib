import Langlands.TraceFormula.GeneralLinearBaseChangeGoodPlaces
import Langlands.BaseChange.AlgebraRestrictionBaseChange

/-!
# Good places for the restriction-of-scalars embedding

Let `L/K` be an extension of number fields and `b` a `K`-basis of `L`. At a finite place `v` of `K`
the basis `1 ⊗ b_k` of `E_v = K_v ⊗_K L` over `K_v` defines the local embedding
`ι_v : GL_m(E_v) → GL_{ml}(K_v)`. At all but finitely many `v` (`IsGoodBasisPlace`): the vectors
`1 ⊗ b_k` lie in `O_{E_v}` (`localIntegers K L v`), and the coordinates in `b` of `1`, of the
products `b_i b_j` and of a `ℤ`-basis of `𝓞_L` are `v`-integral. At such a place an element of
`E_v` lies in `O_{E_v}` exactly when its coordinates lie in `O_v`
(`mem_localIntegers_iff_repr`), and `ι_v(x) ∈ GL_{ml}(O_v)` exactly when `x ∈ GL_m(O_{E_v})`
(`algebraRestrictionEmbedding_mem_integralSubgroup_iff`). See `CyclicInductionGoodPlaces.md`.
-/

noncomputable section

universe u

open scoped TensorProduct
open Langlands.Global Langlands.BaseChange Langlands.GeneralLinearGroup

namespace Langlands.TraceFormula

open scoped Langlands.TraceFormula.PlaceCompletion

set_option linter.unusedSectionVars false

variable (K : Type u) [Field K] [NumberField K] (L : Type u) [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L)

/-- The basis `1 ⊗ b_k` of `E_v = K_v ⊗_K L` over `K_v`. -/
abbrev localBasis (i : Place K) :
    Module.Basis (Fin l) (placeCompletion K i) (LocalBaseChangeAlgebra K L i) :=
  b.baseChange (placeCompletion K i)

theorem localBasis_apply (i : Place K) (k : Fin l) :
    localBasis K L b i k = upperRationalLocalMap K L i (b k) := by
  exact Module.Basis.baseChange_apply (placeCompletion K i) b k

theorem localBasis_repr_upperRationalLocalMap (i : Place K) (y : L) (k : Fin l) :
    (localBasis K L b i).repr (upperRationalLocalMap K L i y) k =
      algebraMap K (placeCompletion K i) (b.repr y k) := by
  change (b.baseChange (placeCompletion K i)).repr ((1 : placeCompletion K i) ⊗ₜ[K] y) k = _
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

/-- A finite place where the basis `b` is integral with integral structure constants. -/
structure IsGoodBasisPlace (v : FinitePlace K) : Prop where
  basis_mem : ∀ k, upperRationalLocalMap K L (.inr v) (b k) ∈ localIntegers K L v
  repr_one : ∀ k, algebraMap K (placeCompletion K (.inr v)) (b.repr 1 k) ∈ placeIntegers K v
  repr_mul : ∀ i j k,
    algebraMap K (placeCompletion K (.inr v)) (b.repr (b i * b j) k) ∈ placeIntegers K v
  repr_integers : ∀ (j : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers L)) k,
    algebraMap K (placeCompletion K (.inr v))
      (b.repr ((NumberField.RingOfIntegers.basis L j : NumberField.RingOfIntegers L) : L) k) ∈
        placeIntegers K v

theorem eventually_isGoodBasisPlace :
    ∀ᶠ v : FinitePlace K in Filter.cofinite, IsGoodBasisPlace K L b v := by
  have h1 := Filter.eventually_all.mpr fun k =>
    eventually_upperRationalLocalMap_mem_localIntegers K L (b k)
  have h2 := eventually_forall_algebraMap_mem_placeIntegers K (fun k => b.repr 1 k)
  have h3 := eventually_forall_algebraMap_mem_placeIntegers K
    (fun p : Fin l × Fin l × Fin l => b.repr (b p.1 * b p.2.1) p.2.2)
  have h4 := eventually_forall_algebraMap_mem_placeIntegers K
    (fun p : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers L) × Fin l =>
      b.repr ((NumberField.RingOfIntegers.basis L p.1 : NumberField.RingOfIntegers L) : L) p.2)
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  exact ⟨hv1, hv2, fun i j k => hv3 (i, j, k), fun j k => hv4 (j, k)⟩

variable {K L b}

/-- At a good place, the elements of `E_v` with `v`-integral coordinates form a subring. -/
def integralCoordinateSubring {v : FinitePlace K} (hv : IsGoodBasisPlace K L b v) :
    Subring (LocalBaseChangeAlgebra K L (.inr v)) where
  carrier := {z | ∀ k, (localBasis K L b (.inr v)).repr z k ∈ placeIntegers K v}
  add_mem' {z w} hz hw k := by
    rw [map_add, Finsupp.add_apply]
    exact add_mem (hz k) (hw k)
  zero_mem' k := by
    rw [map_zero, Finsupp.zero_apply]
    exact zero_mem _
  neg_mem' {z} hz k := by
    rw [map_neg, Finsupp.neg_apply]
    exact neg_mem (hz k)
  one_mem' k := by
    have h1 : (1 : LocalBaseChangeAlgebra K L (.inr v)) = upperRationalLocalMap K L (.inr v) 1 :=
      (map_one _).symm
    rw [h1, localBasis_repr_upperRationalLocalMap]
    exact hv.repr_one k
  mul_mem' {z w} hz hw k := by
    rw [← (localBasis K L b (.inr v)).sum_repr z, ← (localBasis K L b (.inr v)).sum_repr w]
    simp only [Finset.sum_mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, localBasis_apply, localBasis_apply,
      ← map_mul, localBasis_repr_upperRationalLocalMap, smul_eq_mul]
    exact mul_mem (mul_mem (hz i) (hw j)) (hv.repr_mul i j k)

/-- At a good place, an element of `E_v` is in `O_{E_v}` exactly when its coordinates in the basis
`1 ⊗ b_k` are in `O_v`. -/
theorem mem_localIntegers_iff_repr {v : FinitePlace K} (hv : IsGoodBasisPlace K L b v)
    (z : LocalBaseChangeAlgebra K L (.inr v)) :
    z ∈ localIntegers K L v ↔ ∀ k, (localBasis K L b (.inr v)).repr z k ∈ placeIntegers K v := by
  constructor
  · intro hz
    change z ∈ integralCoordinateSubring hv
    refine (Subring.closure_le.mpr ?_) hz
    rintro _ (⟨c, rfl⟩ | ⟨y, rfl⟩)
    · intro k
      change (localBasis K L b (.inr v)).repr (algebraMap (placeCompletion K (.inr v))
        (LocalBaseChangeAlgebra K L (.inr v))
          (show placeCompletion K (.inr v) from (c : v.adicCompletion K))) k ∈ _
      rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine mul_mem c.2 ?_
      have h1 : (1 : LocalBaseChangeAlgebra K L (.inr v)) = upperRationalLocalMap K L (.inr v) 1 :=
        (map_one _).symm
      rw [h1, localBasis_repr_upperRationalLocalMap]
      exact hv.repr_one k
    · intro k
      change (localBasis K L b (.inr v)).repr (upperRationalLocalMap K L (.inr v) (y : L)) k ∈ _
      rw [localBasis_repr_upperRationalLocalMap]
      have hy : ((y : NumberField.RingOfIntegers L) : L) =
          ∑ j, ((NumberField.RingOfIntegers.basis L).repr y j : ℤ) •
            ((NumberField.RingOfIntegers.basis L j : NumberField.RingOfIntegers L) : L) := by
        conv_lhs => rw [← (NumberField.RingOfIntegers.basis L).sum_repr y]
        push_cast
        rfl
      rw [hy, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum]
      refine Subring.sum_mem _ fun j _ => ?_
      rw [map_zsmul, Finsupp.smul_apply, map_zsmul]
      exact zsmul_mem (hv.repr_integers j k) _
  · intro hz
    rw [← (localBasis K L b (.inr v)).sum_repr z]
    refine Subring.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def, localBasis_apply]
    exact mul_mem (algebraMap_mem_localIntegers K L v (hz k)) (hv.basis_mem k)

theorem mem_localIntegers_iff_entries {v : FinitePlace K} (hv : IsGoodBasisPlace K L b v)
    (y : LocalBaseChangeAlgebra K L (.inr v)) :
    y ∈ localIntegers K L v ↔ ∀ k k',
      Algebra.leftMulMatrix (localBasis K L b (.inr v)) y k k' ∈ placeIntegers K v := by
  simp only [Algebra.leftMulMatrix_eq_repr_mul]
  constructor
  · intro hy k k'
    rw [localBasis_apply]
    exact (mem_localIntegers_iff_repr hv _).mp (mul_mem hy (hv.basis_mem k')) k
  · intro hy
    have hmem : ∀ k', y * localBasis K L b (.inr v) k' ∈ localIntegers K L v := fun k' =>
      (mem_localIntegers_iff_repr hv _).mpr fun k => hy k k'
    have h1 : y = ∑ k', (localBasis K L b (.inr v)).repr 1 k' •
        (y * localBasis K L b (.inr v) k') := by
      conv_lhs => rw [← mul_one y, ← (localBasis K L b (.inr v)).sum_repr 1, Finset.mul_sum]
      simp only [mul_smul_comm]
    rw [h1]
    refine Subring.sum_mem _ fun k' _ => ?_
    rw [Algebra.smul_def]
    refine mul_mem (algebraMap_mem_localIntegers K L v ?_) (hmem k')
    have h1 : (1 : LocalBaseChangeAlgebra K L (.inr v)) = upperRationalLocalMap K L (.inr v) 1 :=
      (map_one _).symm
    rw [h1, localBasis_repr_upperRationalLocalMap]
    exact hv.repr_one k'

/-- At a good place, `ι_v(x) ∈ GL_{ml}(O_v)` exactly when `x ∈ GL_m(O_{E_v})`. -/
theorem algebraRestrictionEmbedding_mem_integralSubgroup_iff {v : FinitePlace K}
    (hv : IsGoodBasisPlace K L b v) (m : ℕ) (x : GL (Fin m) (LocalBaseChangeAlgebra K L (.inr v))) :
    algebraRestrictionEmbedding (localBasis K L b (.inr v)) m x ∈
        integralSubgroup (Fin (m * l)) (placeIntegers K v) ↔
      x ∈ integralSubgroup (Fin m) (localIntegers K L v) := by
  have key : ∀ X : Matrix (Fin m) (Fin m) (LocalBaseChangeAlgebra K L (.inr v)),
      (∀ p q, algebraRestrictionMatrixAlgHom (localBasis K L b (.inr v)) m X p q ∈
        placeIntegers K v) ↔ ∀ i j, X i j ∈ localIntegers K L v := by
    intro X
    constructor
    · intro h i j
      rw [mem_localIntegers_iff_entries hv]
      intro k k'
      have := h (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k'))
      rwa [algebraRestrictionMatrixAlgHom_apply] at this
    · intro h p q
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
      rw [algebraRestrictionMatrixAlgHom_apply]
      exact (mem_localIntegers_iff_entries hv _).mp (h i j) k k'
  rw [mem_integralSubgroup, mem_integralSubgroup, ← map_inv]
  exact and_congr (key x.val) (key (x⁻¹).val)

end Langlands.TraceFormula
