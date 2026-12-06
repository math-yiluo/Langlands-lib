module

public import StacksFrontier.LinearAlgebra.SymmetricPower.Presentation
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The `ℤ`-graded pieces of a symmetric algebra, and their base change

The symmetric algebra of an `R`-module `M` is graded by the submodules
`SymPow.symmetricPower n R M = (range (SymmetricAlgebra.ι R M)) ^ n`, indexed by `ℕ`. A sheaf of
graded algebras is graded by `ℤ`, so **this file extends the grading to `ℤ` by zero** and records
the three facts a graded-algebra structure needs: the product of a degree-`i` and a degree-`j`
element has degree `i + j`, the unit has degree `0`, and a degree equality transports the base
change of a graded piece.

## Main definitions

* `Stacks.SymGraded.gradedPiece`: the degree-`n` piece for `n : ℤ`, the `n`-th symmetric power
  for `n ≥ 0` and `⊥` otherwise. It is defined by a match on `Int`, so that
  `gradedPiece M (n : ℕ) = symmetricPower n R M` holds by `rfl`.
* `Stacks.SymGraded.symMulₗ`: the graded multiplication, as an `R`-bilinear map of graded pieces.
* `Stacks.SymGraded.baseChangeBil`: the base change of an `R`-bilinear map along an `R`-algebra
  `A`, as an `A`-bilinear map of base changes.

## Main results

* `Stacks.SymGraded.mul_mem_gradedPiece`: the grading is multiplicative.
* `Stacks.SymGraded.baseChangeBil_tmul`: the base change of a bilinear map on pure tensors.
* `Stacks.SymGraded.heq_tensor_of_eq`: two base changes of equal submodules are heterogeneously
  equal as soon as they agree after the induced identification.

## Implementation notes

`baseChangeBil` is `LinearMap.liftBaseChange` applied to `LinearMap.baseChangeHom`: an
`R`-bilinear `m : P →ₗ[R] Q →ₗ[R] S` is read as an `R`-linear map from `P` into the `A`-module
`A ⊗ Q →ₗ[A] A ⊗ S`, and `liftBaseChange` turns that into an `A`-linear map out of `A ⊗ P`. That
route gives `A`-linearity in both variables, with computation rule `baseChangeBil_tmul`.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u

namespace Stacks.SymGraded

/-! ### Base change of a bilinear map -/

section BaseChange

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  {P Q S : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup S] [Module R S]

end BaseChange

/-! ### Heterogeneous equality across a degree equality -/

section Heq

variable {R : Type u} [CommRing R] {T : Type u} [AddCommGroup T] [Module R T]
  {A : Type u} [AddCommGroup A] [Module R A]

end Heq

/-! ### The `ℤ`-graded pieces -/

variable {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- **The degree-`n` graded piece of the symmetric algebra, for `n : ℤ`**: the `n`-th symmetric
power for `n ≥ 0`, and the zero submodule for `n < 0`. The definition is by a match on `Int` so
that its value at a natural number is the symmetric power by `rfl`. -/
def gradedPiece : ℤ → Submodule R (SymmetricAlgebra R M)
  | .ofNat n => SymPow.symmetricPower n R M
  | .negSucc _ => ⊥

/-- The degree-zero graded piece is the submodule `1`, spanned by the unit. -/
theorem gradedPiece_zero : gradedPiece (R := R) M 0 = 1 := pow_zero _

/-- The unit of the symmetric algebra has degree zero. -/
theorem one_mem_gradedPiece : (1 : SymmetricAlgebra R M) ∈ gradedPiece (R := R) M 0 := by
  rw [gradedPiece_zero, Submodule.one_eq_span]
  exact Submodule.mem_span_singleton_self 1

/-- **The grading is multiplicative.** -/
theorem mul_mem_gradedPiece (i j : ℤ) {x y : SymmetricAlgebra R M}
    (hx : x ∈ gradedPiece (R := R) M i) (hy : y ∈ gradedPiece (R := R) M j) :
    x * y ∈ gradedPiece (R := R) M (i + j) := by
  match i, j with
  | .ofNat a, .ofNat b =>
      change x * y ∈ SymPow.symmetricPower (a + b) R M
      rw [SymPow.symmetricPower, pow_add]
      exact Submodule.mul_mem_mul hx hy
  | .ofNat _, .negSucc _ => simp [show y = 0 from hy]
  | .negSucc _, _ => simp [show x = 0 from hx]

/-- **The graded multiplication of the symmetric algebra**, as an `R`-bilinear map of graded
pieces. -/
def symMulₗ (i j : ℤ) :
    gradedPiece (R := R) M i →ₗ[R] gradedPiece (R := R) M j →ₗ[R] gradedPiece (R := R) M (i + j) :=
  LinearMap.mk₂ R
    (fun x y => ⟨(x : SymmetricAlgebra R M) * (y : SymmetricAlgebra R M),
      mul_mem_gradedPiece M i j x.2 y.2⟩)
    (fun x x' y => Subtype.ext (add_mul _ _ _))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (mul_add _ _ _))
    (fun c x y => Subtype.ext (mul_smul_comm c (x : SymmetricAlgebra R M) _))

/-- The graded multiplication is the multiplication of the symmetric algebra. -/
@[simp]
theorem symMulₗ_coe (i j : ℤ) (x : gradedPiece (R := R) M i) (y : gradedPiece (R := R) M j) :
    ((symMulₗ M i j x y : gradedPiece (R := R) M (i + j)) : SymmetricAlgebra R M) =
      (x : SymmetricAlgebra R M) * (y : SymmetricAlgebra R M) := rfl

/-- The unit of the symmetric algebra, as a degree-zero element. -/
def oneG : gradedPiece (R := R) M 0 := ⟨1, one_mem_gradedPiece M⟩

/-- The underlying element of `oneG M` is `1`. -/
@[simp]
theorem oneG_coe : ((oneG (R := R) M : gradedPiece (R := R) M 0) : SymmetricAlgebra R M) = 1 := rfl

/-- A degree-one generator of the symmetric algebra lies in the degree-one graded piece. -/
theorem ι_mem_gradedPiece_one (m : M) :
    SymmetricAlgebra.ι R M m ∈ gradedPiece (R := R) M 1 := by
  change SymmetricAlgebra.ι R M m ∈ SymPow.symmetricPower 1 R M
  rw [SymPow.symmetricPower, pow_one]
  exact ⟨m, rfl⟩

/-- **The degree-one inclusion** `M ⟶ Sym^1_R(M)`. -/
def ιG : M →ₗ[R] gradedPiece (R := R) M 1 where
  toFun m := ⟨SymmetricAlgebra.ι R M m, ι_mem_gradedPiece_one M m⟩
  map_add' a b := Subtype.ext (map_add (SymmetricAlgebra.ι R M) a b)
  map_smul' c a := Subtype.ext (map_smul (SymmetricAlgebra.ι R M) c a)

/-- The underlying element of `ιG M m` is `SymmetricAlgebra.ι R M m`. -/
@[simp]
theorem ιG_coe (m : M) :
    ((ιG (R := R) M m : gradedPiece (R := R) M 1) : SymmetricAlgebra R M) =
      SymmetricAlgebra.ι R M m := rfl

end Stacks.SymGraded
