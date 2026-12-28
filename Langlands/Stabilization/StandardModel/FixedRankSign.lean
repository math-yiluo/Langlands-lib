import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The determinant of a finite order lattice map -/
noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel.FixedRankSign

variable {k : ℕ}

theorem matrix {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℤ)
    (hk : 0 < k) (hp : M^k = 1) (hd : (M - 1).det ≠ 0) :
    M.det = (-1)^Fintype.card I := by
  let q (i : ℕ) := (M^i)ᴴ * M^i
  let J := ∑ i ∈ Finset.range k, q i
  have hdet : M.det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hp
    rw [Matrix.det_pow,h,zero_pow hk.ne',Matrix.det_one] at he
    exact zero_ne_one he
  have hJ : J.det ≠ 0 := by
    apply ne_of_gt
    apply Matrix.PosDef.det_pos
    apply Matrix.posDef_sum (Finset.nonempty_range_iff.mpr hk.ne')
    intro i _
    apply Matrix.PosDef.conjTranspose_mul_self
    apply Matrix.mulVec_injective_of_det_ne_zero
    rw [Matrix.det_pow]
    exact pow_ne_zero i hdet
  have he : Mᴴ * J * M = J := by
    have h (i : ℕ) : Mᴴ * q i * M = q (i+1) := by
      simp only [q,pow_succ,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    unfold J
    simp_rw [Finset.mul_sum,Finset.sum_mul,h]
    have h0 : q k = q 0 := by unfold q; rw [hp,pow_zero]
    apply add_right_cancel (b := q 0)
    exact (Finset.sum_range_succ' q k).symm.trans (by rw [Finset.sum_range_succ,h0])
  have eq : (M - 1)ᴴ * J * M = J * (-(M - 1)) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,one_mul,sub_mul,he,
      neg_sub,mul_sub,mul_one]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,star_trivial,Matrix.det_mul,
    Matrix.det_neg] at h
  apply mul_left_cancel₀ (mul_ne_zero hd hJ)
  exact h.trans (by ring)

variable {V : Type} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]

theorem regular (f : Module.End ℤ V) (hk : 0 < k) (hp : f^k = 1)
    (h : ∀ x, f x = x → x = 0) : f.det = (-1)^Module.finrank ℤ V := by
  let b := Module.finBasis ℤ V
  have hd : (f - 1).det ≠ 0 := by
    rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot']
    intro x hx
    exact h x (sub_eq_zero.mp hx)
  rw [← LinearMap.det_toMatrix b] at hd ⊢
  rw [map_sub,LinearMap.toMatrix_one] at hd
  rw [matrix _ hk (by rw [LinearMap.toMatrix_pow,hp,LinearMap.toMatrix_one]) hd,Fintype.card_fin]

omit [Module.Finite ℤ V] in
theorem difference (f : Module.End ℤ V) (hk : 0 < k) (hp : f^k = 1)
    (x : V) (h : f (f x - x) = f x - x) : f x = x := by
  have he (i : ℕ) : (f^i) x = x + (i : ℤ) • (f x - x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_add,map_zsmul,h,Nat.cast_succ,add_zsmul,one_zsmul]
      abel
  have e := he k
  rw [hp,Module.End.one_apply,eq_comm,add_eq_left] at e
  have h' : (k : ℤ) = 0 ∨ f x - x = 0 := smul_eq_zero.mp e
  exact sub_eq_zero.mp (h'.resolve_left (by exact_mod_cast hk.ne'))

theorem sign (f : Module.End ℤ V) (hk : 0 < k) (hp : f^k = 1) :
    f.det * (-1)^Module.finrank ℤ V =
      (-1)^Module.finrank ℤ (LinearMap.ker (f - 1)) := by
  let W := LinearMap.ker (f - 1)
  have hfix (x : V) : x ∈ W ↔ f x = x := by
    rw [show W = _ from rfl,LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,
      sub_eq_zero]
  have hW : W ≤ W.comap f := fun x hx => by
    show f x ∈ W
    rwa [(hfix x).mp hx]
  have he : f.restrict (p := W) (q := W) hW = (1 : Module.End ℤ W) := by
    ext x : 1
    exact Subtype.ext ((hfix _).mp x.property)
  let g := W.mapQ W f hW
  have : Module.Free ℤ (V ⧸ W) := Module.Free.of_equiv (f - 1).quotKerEquivRange.symm
  have hg (i : ℕ) (x : V) : (g^i) (W.mkQ x) = W.mkQ ((f^i) x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      rfl
  have hgk : g^k = 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    rw [hg,hp,Module.End.one_apply,Module.End.one_apply]
  have hg' : ∀ y, g y = y → y = 0 := by
    intro y hy
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    change W.mkQ (f x) = W.mkQ x at hy
    have hx : f x - x ∈ W := by
      rw [← W.ker_mkQ,LinearMap.mem_ker,map_sub,hy,sub_self]
    rw [← LinearMap.mem_ker,W.ker_mkQ,hfix]
    exact difference f hk hp x ((hfix _).mp hx)
  rw [LinearMap.det_eq_det_mul_det W f hW,he,map_one,one_mul,regular g hk hgk hg',
    ← W.finrank_quotient_add_finrank,pow_add,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end Langlands.Stabilization.StandardModel.FixedRankSign
