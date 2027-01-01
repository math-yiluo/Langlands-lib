import Langlands.Stabilization.StandardModel.ArthurStandard

/-! # Tensor coordinates for the standard factors -/

noncomputable section
set_option autoImplicit false
open scoped Classical Kronecker Matrix

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter ArthurPower ArthurTensor

namespace ArthurStandard

universe u v

variable {I : Type u} {J : Type v} {m n : ℕ}

private abbrev Row (m n : ℕ) := (j : Slots m n) → Space (degree m n j)

private structure Model (m n : ℕ) where
  f : (j : Slots m n) → Space (degree m n j) →ₗ[ℂ] Grid m n
  hf : Function.Bijective (fun x : Row m n => ∑ j, f j (x j))
  hg : ∀ j g v, f j (act (degree m n j) g v) = both m n g (f j v)
  hp : ∀ (j : Slots m n) v, Parity j (f j v)

private theorem exists_model (h : Splits m n (min m n)) : Nonempty (Model m n) := by
  obtain ⟨f,hf,hg,hp⟩ := h
  exact ⟨⟨f,hf,hg,hp⟩⟩

private def cell (x : Full I J m n) (a : I) (b : J) : Grid m n := fun ij => x (a,ij.1) (b,ij.2)

private theorem cell_ext {x y : Full I J m n} (h : ∀ a b, cell x a b = cell y a b) : x = y := by
  exact Matrix.ext fun ⟨a,i⟩ ⟨b,j⟩ => congrFun (h a b) (i,j)

private def combine (D : Model m n) : Parts I J m n →ₗ[ℂ] Full I J m n where
  toFun x := Matrix.of fun ai bj => ∑ j, D.f j (x j ai.1 bj.1) (ai.2,bj.2)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

private theorem cell_combine (D : Model m n) (x : Parts I J m n) (a : I) (b : J) :
    cell (combine D x) a b = ∑ j, D.f j (x j a b) := by
  funext ij
  simp [cell, combine, Finset.sum_apply]

private theorem combine_bijective (D : Model m n) :
    Function.Bijective (combine (I := I) (J := J) D) := by
  constructor
  · intro x y h
    funext j
    refine Matrix.ext fun a b => ?_
    have he : cell (combine D x) a b = cell (combine D y) a b :=
      congrArg (fun z => cell z a b) h
    rw [cell_combine, cell_combine] at he
    have hinj := D.hf.injective
    exact congrFun (@hinj (fun k => x k a b) (fun k => y k a b) he) j
  · intro z
    choose x hx using fun a b => D.hf.surjective (cell z a b)
    refine ⟨fun j => Matrix.of fun a b => x a b j, cell_ext fun a b => ?_⟩
    rw [cell_combine]
    exact hx a b

private def equiv (D : Model m n) : Parts I J m n ≃ₗ[ℂ] Full I J m n :=
  LinearEquiv.ofBijective (combine D) (combine_bijective D)

private theorem cell_mul [Fintype I] [Fintype J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (g : SL₂) (z : Full I J m n) (a : I) (b : J) :
    cell ((A ⊗ₖ plane m g) * z * (B ⊗ₖ plane n g)ᵀ) a b =
      ∑ c, ∑ d, (A a c * B b d) • both m n g (cell z c d) := by
  funext ⟨i,j⟩
  change ((A ⊗ₖ plane m g) * z * (B ⊗ₖ plane n g)ᵀ) (a,i) (b,j) =
    (∑ c, ∑ d, (A a c * B b d) • (plane m g ⊗ₖ plane n g).mulVec (cell z c d)) (i,j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.mulVec, dotProduct, cell, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem compatible [Fintype I] [Fintype J] (D : Model m n) :
    Compatible (equiv (I := I) (J := J) D) := by
  intro A B g x
  apply cell_ext
  intro a b
  rw [cell_mul]
  change cell (combine D (fun j => onPart A B g (x j))) a b =
    ∑ c, ∑ d, (A a c * B b d) • both m n g (cell (combine D x) c d)
  simp only [cell_combine, onPart, Matrix.of_apply, map_sum, map_smul, D.hg, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

private def swap (x : Parts I I m m) : Parts I I m m :=
  fun j => (-1 : ℂ) ^ j.val • (x j)ᵀ

private theorem transpose (D : Model m m) (x : Parts I I m m) :
    equiv D (swap x) = (equiv D x)ᵀ := by
  refine Matrix.ext fun ⟨a,i⟩ ⟨b,k⟩ => ?_
  change (∑ j, D.f j ((swap x) j a b) (i,k)) = ∑ j, D.f j (x j b a) (k,i)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [swap, Matrix.smul_apply, Matrix.transpose_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact (D.hp j (x j b a) rfl i k).symm

private theorem swap_iff (x : Parts I I m m) (η : ℂ) :
    swap x = η • x ↔ ∀ j, (x j)ᵀ = (η * (-1 : ℂ) ^ j.val) • x j := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  change (-1 : ℂ)^j.val • (x j)ᵀ = η • x j ↔ _
  have hs : (-1 : ℂ)^j.val * (-1 : ℂ)^j.val = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  constructor
  · intro h
    rw [mul_comm η, mul_smul, ← h, ← mul_smul, hs, one_smul]
  · intro h
    rw [h, ← mul_smul, mul_comm η, ← mul_assoc, hs, one_mul]

private theorem diagonal [Fintype I] (D : Model m m) : Diagonal (equiv (I := I) (J := I) D) := by
  constructor
  · intro η x
    rw [← transpose, ← map_smul, (equiv D).injective.eq_iff, swap_iff]
  · intro A B g η x
    rw [compatible D, ← transpose, ← map_smul]
    have he : (fun j : Slots m m => (η * (-1 : ℂ) ^ j.val) • (x j)ᵀ) = η • swap x := by
      funext j
      exact mul_smul _ _ _
    rw [he]

end ArthurStandard

open ArthurStandard

universe u v

theorem arthurStandard : ArthurStandardStatement.{u,v} := by
  intro ha ht
  constructor
  · intro I J _ _ m n
    obtain ⟨D⟩ := exists_model ((ht ha).1 m n)
    exact ⟨equiv D, compatible D⟩
  · intro I _ m
    obtain ⟨D⟩ := exists_model ((ht ha).1 m m)
    exact ⟨equiv D, compatible D, diagonal D⟩

end Langlands.Stabilization.StandardModel
