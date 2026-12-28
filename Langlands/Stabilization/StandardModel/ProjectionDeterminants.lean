import Langlands.Stabilization.StandardModel.TorusCentralizer
import Langlands.Stabilization.StandardModel.GenericDecomposition

/-! # Determinants on invariant summands -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ProjectionDeterminants

open Endoscopy.Parameter TangentExp MvPolynomial
variable {n : ℕ} {G : Subgroup (ComplexGL n)}

structure Projection (G : Subgroup (ComplexGL n)) where
  P : Mat n
  idem : P * P = P
  comm : ∀ x ∈ G, Commute P x.val

def block (P : Mat n) (x : ComplexGL n) := 1 + P * (x.val - 1)

theorem block_one (P : Mat n) : block P 1 = 1 := by simp [block]

theorem block_mul (p : Projection G) {x : ComplexGL n} (hx : x ∈ G) (y : ComplexGL n) :
    block p.P (x*y) = block p.P x * block p.P y := by
  have he : p.P * (x.val-1) * p.P = p.P * (x.val-1) := by
    rw [mul_assoc, ((p.comm _ hx).sub_right (Commute.one_right _)).eq.symm, ← mul_assoc, p.idem]
  unfold block
  rw [Units.val_mul,add_mul,one_mul,mul_add,mul_one,← mul_assoc _ p.P,he]
  noncomm_ring

def kernel (G : Subgroup (ComplexGL n)) : Subgroup (ComplexGL n) where
  carrier := {x | x ∈ G ∧ ∀ p : Projection G, (block p.P x).det = 1}
  one_mem' := ⟨G.one_mem,fun p => by rw [block_one,Matrix.det_one]⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨G.mul_mem hx hy, fun p => by rw [block_mul p hx,Matrix.det_mul,ex,ey,one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    refine ⟨G.inv_mem hx,fun p => ?_⟩
    have h := congrArg Matrix.det (block_mul p hx x⁻¹)
    rwa [mul_inv_cancel,block_one,Matrix.det_one,Matrix.det_mul,ex,one_mul,eq_comm] at h

theorem normal (g : ComplexGL n) (hg : g ∈ G) (x : ComplexGL n) (hx : x ∈ kernel G) :
    g*x*g⁻¹ ∈ kernel G := by
  refine ⟨G.mul_mem (G.mul_mem hg hx.1) (G.inv_mem hg),fun p => ?_⟩
  rw [block_mul p (G.mul_mem hg hx.1),block_mul p hg,Matrix.det_mul,Matrix.det_mul,
    hx.2 p,mul_one,← Matrix.det_mul,← block_mul p hg,mul_inv_cancel,block_one,Matrix.det_one]

theorem algebraic (ha : Algebraic G) : Algebraic (kernel G) := by
  intro x hx
  refine ⟨ha x (fun q hq => hx q fun y hy => hq y hy.1), fun p => ?_⟩
  let B : Matrix (Fin n) (Fin n) (Pol n) := Matrix.of fun i j => X (i,j)
  let A : Matrix (Fin n) (Fin n) (Pol n) := C.mapMatrix p.P
  let q : Pol n := (1 + A * (B-1)).det - 1
  have he (y : ComplexGL n) : eval (vec y.val) q = (block p.P y).det - 1 := by
    have ea : (eval (vec y.val)).mapMatrix A = p.P := by ext; simp [A]
    have eb : (eval (vec y.val)).mapMatrix B = y.val := by ext; simp [B,vec]
    unfold q block
    rw [map_sub,RingHom.map_det,map_add,map_mul,map_sub,ea,eb,map_one,map_one]
  apply sub_eq_zero.mp
  rw [← he]
  apply hx
  intro y hy
  exact (he y).trans (sub_eq_zero.mpr (hy.2 p))

theorem det (X : Mat n) (h : IsNilpotent (X-1)) : X.det = 1 := by
  have hn : IsNilpotent (1-X) := by simpa using h.neg
  have he := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  have hv := congrArg (Polynomial.eval (1 : ℂ)) he
  rw [Matrix.eval_charpoly,map_one,sub_sub_cancel] at hv
  simpa using hv

theorem mem_of_unipotent {x : ComplexGL n} (hx : x ∈ G) (h : IsNilpotent (x.val-1)) :
    x ∈ kernel G := by
  refine ⟨hx,fun p => det _ ?_⟩
  rw [block,add_sub_cancel_left]
  exact ((p.comm _ hx).sub_right (Commute.one_right _)).isNilpotent_mul_left h

theorem vanishing (P : Mat n) (hp : P * P = P)
    (hd : ∀ t : ℂ, t ≠ 0 → (1 + (t-1) • P).det = 1) : P = 0 := by
  let A : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C ((1 : Mat n) i j) +
      (Polynomial.X - 1) * Polynomial.C (P i j)
  have he (t : ℂ) : A.det.eval t = (1 + (t-1) • P).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [A, Matrix.add_apply, Matrix.smul_apply]
  have h : A.det - 1 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_univ (α := ℂ)).sdiff (Set.finite_singleton 0) |>.mono ?_
    intro t ht
    change (A.det-1).eval t = 0
    rw [Polynomial.eval_sub,Polynomial.eval_one,he,hd t ht.2,sub_self]
  have e := he 0
  rw [sub_eq_zero.mp h,Polynomial.eval_one,zero_sub,neg_smul,one_smul,← sub_eq_add_neg] at e
  have hm := Matrix.nonsing_inv_mul (1-P) (show IsUnit (1-P).det by rw [← e]; exact isUnit_one)
  calc
    P = (1-P)⁻¹ * ((1-P)*P) := by rw [← mul_assoc,hm,one_mul]
    _ = 0 := by rw [sub_mul,one_mul,hp,sub_self,mul_zero]

end Langlands.Stabilization.StandardModel.ProjectionDeterminants
