import Langlands.Stabilization.StandardModel.CommonSpecialization
import Langlands.Stabilization.StandardModel.GenericExponential

/-! Specializations of families of invertible matrices. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.MatrixSpecialization

open Endoscopy.Parameter Coefficient TangentExp MvPolynomial

variable {X ι : Type} {n : ℕ} {A : Subalgebra ℂ (X → ℂ)} {φ : A →ₐ[ℂ] ℂ}

def Takes (φ : A →ₐ[ℂ] ℂ) (f : X → ℂ) (v : ℂ) : Prop :=
  ∃ u : A, u.val = f ∧ φ u = v

namespace Takes

variable {f g : X → ℂ} {u v : ℂ}

theorem mem (h : Takes φ f v) : f ∈ A := by
  obtain ⟨a,rfl,_⟩ := h
  exact a.property

theorem value (h : Takes φ f v) (hf : f ∈ A) : φ ⟨f,hf⟩ = v := by
  obtain ⟨a,rfl,rfl⟩ := h
  rfl

theorem constant (φ : A →ₐ[ℂ] ℂ) (u : ℂ) : Takes φ (fun _ => u) u :=
  ⟨algebraMap ℂ A u,rfl,φ.commutes u⟩

theorem eq (h : Takes φ f u) (he : ∀ x, f x = v) : u = v := by
  obtain ⟨a,rfl,rfl⟩ := h
  have e : a = algebraMap ℂ A v := Subtype.ext (funext he)
  rw [e]
  exact φ.commutes v

theorem sub (h : Takes φ f u) (k : Takes φ g v) :
    Takes φ (fun x => f x - g x) (u-v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,rfl,map_sub φ _ _⟩

theorem mul (h : Takes φ f u) (k : Takes φ g v) :
    Takes φ (fun x => f x * g x) (u*v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a*b,rfl,map_mul φ _ _⟩

theorem sum [Fintype ι] {f : ι → X → ℂ} {u : ι → ℂ} (h : ∀ i, Takes φ (f i) (u i)) :
    Takes φ (fun x => ∑ i, f i x) (∑ i, u i) := by
  choose a ha hb using h
  refine ⟨∑ i, a i,?_,by rw [map_sum]; simp only [hb]⟩
  funext x
  change A.val (∑ i, a i) x = _
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrFun (ha i) x

theorem nonzero (h : Takes φ f u) (hi : (fun x => (f x)⁻¹) ∈ A)
    (hn : ∀ x, f x ≠ 0) : u ≠ 0 := by
  let a : A := ⟨_,hi⟩
  have ht : Takes φ (fun x => (f x)⁻¹) (φ a) := ⟨a,rfl,rfl⟩
  exact left_ne_zero_of_mul_eq_one ((h.mul ht).eq fun x => mul_inv_cancel₀ (hn x))

theorem polynomial {f : X → ι → ℂ} {v : ι → ℂ}
    (h : ∀ i, Takes φ (fun x => f x i) (v i)) (p : MvPolynomial ι ℂ) :
    Takes φ (fun x => eval (f x) p) (eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using constant φ c
  | add p q hp hq =>
    obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨b,hb,hb'⟩ := hq
    refine ⟨a+b,?_,by rw [map_add,ha',hb',map_add]⟩
    funext x
    change a.val x + b.val x = _
    rw [ha,hb,map_add]
  | mul_X p i hp => simpa using hp.mul (h i)

end Takes

def MatrixValue (φ : A →ₐ[ℂ] ℂ) (f : X → Mat n) (M : Mat n) : Prop :=
  ∀ i j, Takes φ (fun x => f x i j) (M i j)

variable {f g : X → Mat n} {M N : Mat n}

theorem MatrixValue.mul (h : MatrixValue φ f M) (k : MatrixValue φ g N) :
    MatrixValue φ (fun x => f x * g x) (M*N) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Takes.sum fun l => (h i l).mul (k l j)

theorem MatrixValue.constant (φ : A →ₐ[ℂ] ℂ) (M : Mat n) :
    MatrixValue φ (fun _ => M) M := fun _ _ => Takes.constant φ _

theorem MatrixValue.eq (h : MatrixValue φ f M) (he : ∀ x, f x = N) : M = N :=
  Matrix.ext fun i j => (h i j).eq fun x => congrArg (fun B => B i j) (he x)

theorem matrix (φ : A →ₐ[ℂ] ℂ) (h : ∀ i j, (fun x => f x i j) ∈ A) :
    ∃ M, MatrixValue φ f M :=
  ⟨Matrix.of fun i j => φ ⟨_,h i j⟩,fun i j => ⟨⟨_,h i j⟩,rfl,rfl⟩⟩

theorem group (φ : A →ₐ[ℂ] ℂ) {G : Subgroup (ComplexGL n)} (ha : Algebraic G)
    (a : X → ComplexGL n) (hg : ∀ x, a x ∈ G)
    (h : ∀ u, (fun x => matrixCoords (a x) u) ∈ A) :
    ∃ b ∈ G, MatrixValue φ (fun x => (a x).val) b.val ∧
      MatrixValue φ (fun x => (a x)⁻¹.val) b⁻¹.val := by
  obtain ⟨M,hM⟩ := matrix φ (f := fun x => (a x).val) (fun i j => h (true,i,j))
  obtain ⟨N,hN⟩ := matrix φ (f := fun x => (a x)⁻¹.val) (fun i j => h (false,i,j))
  let b : ComplexGL n := ⟨M,N,(hM.mul hN).eq (fun x => Units.mul_inv _),
    (hN.mul hM).eq (fun x => Units.inv_mul _)⟩
  refine ⟨b,ha b ?_,hM,hN⟩
  intro p hp
  have ht := Takes.polynomial (f := fun x => vec (a x).val) (v := vec M)
    (fun i => hM i.1 i.2) p
  exact ht.eq (fun x => hp _ (hg x))

end Langlands.Stabilization.StandardModel.MatrixSpecialization
