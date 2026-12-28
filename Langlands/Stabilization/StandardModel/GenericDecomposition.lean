import Langlands.Stabilization.StandardModel.CyclicMatrix
import Langlands.Stabilization.StandardModel.EigenvalueGroup
import Langlands.Stabilization.StandardModel.TorusRange

/-! # Decomposing elements passing the eigenvalue tests -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CyclicCoordinates

open Endoscopy.Parameter EigenvalueGroup ShiftPolynomials

variable {n d : ℕ}

theorem unipotent_of_polynomial (u : ComplexGL n)
    (hp : ∀ i j, ∃ p : Pol, ∀ k : ℕ, (u^k).val i j = p.eval (k : ℂ)) :
    IsNilpotent (u.val-1) := by
  let f (ij : Fin n × Fin n) (k : ℕ) := (u^k).val ij.1 ij.2
  let Δ := shift - (1 : Module.End ℂ Seq)
  have h (ij) : ∃ k : ℕ, (Δ ^ k) (f ij) = 0 := by
    obtain ⟨p,he⟩ := hp ij.1 ij.2
    have he' : f ij = weighted 1 p := by funext k; simp only [f,weighted,he,one_pow,one_mul]
    rw [he']
    simpa [Δ] using (shift.mem_maxGenEigenspace 1 _).mp (gen 1 p)
  choose k hk using h
  let m := Finset.univ.sup k
  have hz (ij) : (Δ^m) (f ij) = 0 := by
    have hle : k ij ≤ m := Finset.le_sup (Finset.mem_univ ij)
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hle
    rw [hl,add_comm,pow_add,Module.End.mul_apply,hk,map_zero]
  have he (ij) (r k : ℕ) : ((Δ^r) (f ij)) k =
      ((u.val-1)^r * u.val^k) ij.1 ij.2 := by
    induction r generalizing k with
    | zero => simp [f, Units.val_pow_eq_pow_val]
    | succ r ih =>
      rw [pow_succ' Δ,Module.End.mul_apply]
      change ((Δ^r) (f ij)) (k+1) - ((Δ^r) (f ij)) k = _
      rw [ih,ih,pow_succ (u.val-1),pow_succ' u.val, mul_assoc _ (u.val-1),
        sub_mul,one_mul,mul_sub,Matrix.sub_apply]
  refine ⟨m,?_⟩
  ext i j
  simpa [hz] using (he (i,j) m 0).symm

theorem line_unipotent (ρ : Domain d →* ComplexGL n) (hρ : Entries (fun x => (ρ x).val)) :
    IsNilpotent ((ρ (1,Multiplicative.ofAdd 1)).val - 1) := by
  apply unipotent_of_polynomial
  intro i j
  obtain ⟨p,hp⟩ := line (hρ i j)
  refine ⟨p,fun k => ?_⟩
  rw [← map_pow]
  have he : ((1,Multiplicative.ofAdd 1) : Domain d)^k =
      (1,Multiplicative.ofAdd (k : ℂ)) := by
    apply Prod.ext
    · simp
    · apply Multiplicative.toAdd.injective
      simp
  rw [he]
  exact hp _

theorem decompose {G : Subgroup (ComplexGL n)} (ha : Algebraic G)
    {g : ComplexGL n} (hg : g ∈ G)
    (ht : ∀ i, MvPolynomial.eval (matrixCoords g) (equation n i) ≠ 0) :
    ∃ T : Subgroup (ComplexGL n), T ≤ G ∧ Nonempty (TorusChart T) ∧
      ∃ t ∈ T, ∃ u ∈ G, IsNilpotent (u.val-1) ∧ (∀ z ∈ T, Commute z u) ∧ g = t*u := by
  obtain ⟨D⟩ := chart (fg g) (free g ht)
  obtain ⟨L⟩ := ExponentialPolynomials.logarithms (fg g) (free g ht)
  obtain ⟨ρ,he,hg',hρ⟩ := extend D ha L hg (covered g)
  let v : LaurentImage.Points D.d →* ComplexGL n :=
    { toFun z := ρ (z,1)
      map_one' := map_one ρ
      map_mul' := fun z w => by rw [← map_mul]; simp }
  have hv : LaurentImage.Laurent v := fun i j => torus (hρ i j)
  refine ⟨v.range,?_,LaurentImage.torus_range hv, v D.point, ⟨D.point,rfl⟩,
    ρ (1,Multiplicative.ofAdd 1),hg' _,line_unipotent ρ hρ,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact hg' _
  · rintro _ ⟨z,rfl⟩
    exact (Commute.all (z,1) (1,Multiplicative.ofAdd 1)).map ρ
  · change g = ρ (D.point,1) * _
    refine he.symm.trans ?_
    rw [← map_mul]
    simp [generator]

end Langlands.Stabilization.StandardModel.CyclicCoordinates
