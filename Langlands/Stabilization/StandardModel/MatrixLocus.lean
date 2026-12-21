import Langlands.Stabilization.StandardModel.Barred
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Affine coordinates for matrix groups and their translates -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter MvPolynomial

variable {n : ℕ} {G E : Subgroup (ComplexGL n)}

/-- Coordinates of an invertible matrix together with those of its inverse. -/
def matrixCoords (x : ComplexGL n) (u : Bool × Fin n × Fin n) : ℂ :=
  (if u.1 then x else x⁻¹).val u.2.1 u.2.2

/-- The affine locus of a subset of a general linear group in the two sets of coordinates. -/
def matrixLocus (S : Set (ComplexGL n)) := matrixCoords '' S

theorem matrixCoords_injective : Function.Injective (matrixCoords (n := n)) := by
  intro x y h
  exact Units.ext (Matrix.ext fun i j => congrFun h (true, i, j))

private theorem equations_inv {S : Set (ComplexGL n)} {v : Bool × Fin n × Fin n → ℂ}
    (hv : v ∈ zeroLocus ℂ (vanishingIdeal ℂ (matrixLocus S))) (b : Bool) :
    (Matrix.of fun i j => v (b, i, j)) * (Matrix.of fun i j => v (!b, i, j)) = 1 := by
  ext i j
  let p : MvPolynomial (Bool × Fin n × Fin n) ℂ :=
    (∑ k, X (b, i, k) * X (!b, k, j)) - C ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have hp : p ∈ vanishingIdeal ℂ (matrixLocus S) := by
    rintro _ ⟨x, _, rfl⟩
    have hm : (if b then x else x⁻¹).val * (if !b then x else x⁻¹).val = 1 := by
      cases b <;> simp
    simpa [p, sub_eq_zero, matrixCoords, Matrix.mul_apply] using congrArg (fun A => A i j) hm
  simpa [p, sub_eq_zero, Matrix.mul_apply] using hv p hp

private theorem locus_unit {S : Set (ComplexGL n)} {v : Bool × Fin n × Fin n → ℂ}
    (hv : v ∈ zeroLocus ℂ (vanishingIdeal ℂ (matrixLocus S))) :
    ∃ x : ComplexGL n, matrixCoords x = v := by
  refine ⟨⟨Matrix.of fun i j => v (true, i, j), Matrix.of fun i j => v (false, i, j),
    equations_inv hv true, equations_inv hv false⟩, ?_⟩
  funext ⟨b, i, j⟩
  cases b <;> rfl

/-- Translation of a polynomial in both sets of coordinates. -/
theorem matrixCoords_translate (a b : ComplexGL n)
    (p : MvPolynomial (Bool × Fin n × Fin n) ℂ) :
    ∃ q : MvPolynomial (Bool × Fin n × Fin n) ℂ,
      ∀ x : ComplexGL n, eval (matrixCoords x) q = eval (matrixCoords (a * x * b)) p := by
  let F : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) ℂ := fun u =>
    if u.1 then ∑ k, (∑ j, C (a.val u.2.1 j) * X (true, j, k)) * C (b.val k u.2.2)
    else ∑ k, C (b⁻¹.val u.2.1 k) * (∑ j, X (false, k, j) * C (a⁻¹.val j u.2.2))
  refine ⟨bind₁ F p, fun x => ?_⟩
  change aeval (matrixCoords x) _ = aeval _ _
  rw [aeval_bind₁]
  congr 2
  funext ⟨c, i, j⟩
  cases c <;> simp [F, matrixCoords, Matrix.mul_apply]

/-- Right translates of algebraic matrix subgroups are closed affine loci. -/
theorem Algebraic.locus_translate (ha : Algebraic G) (g : ComplexGL n) :
    zeroLocus ℂ (vanishingIdeal ℂ (matrixLocus {x | x * g⁻¹ ∈ G})) =
      matrixLocus {x | x * g⁻¹ ∈ G} := by
  refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro v hv
  obtain ⟨x, rfl⟩ := locus_unit hv
  refine ⟨x, ha (x * g⁻¹) ?_, rfl⟩
  intro p hp
  obtain ⟨q, hq⟩ := matrixCoords_translate 1 g⁻¹ (rename (Prod.mk true) p)
  simp only [one_mul, eval_rename] at hq
  rw [show eval (fun ij => (x * g⁻¹).val ij.1 ij.2) p = eval (matrixCoords x) q from (hq x).symm]
  apply hv q
  rintro _ ⟨y, hy, rfl⟩
  exact (hq y).trans (hp _ hy)

theorem Algebraic.locus (ha : Algebraic G) :
    zeroLocus ℂ (vanishingIdeal ℂ (matrixLocus (G : Set (ComplexGL n)))) = matrixLocus (G : Set (ComplexGL n)) := by
  simpa using ha.locus_translate 1

private theorem disjoint_ideals {ι : Type} [Finite ι] {S T : Set (ι → ℂ)}
    (hs : zeroLocus ℂ (vanishingIdeal ℂ S) = S) (ht : zeroLocus ℂ (vanishingIdeal ℂ T) = T)
    (hd : Disjoint S T) : vanishingIdeal ℂ S ⊔ vanishingIdeal ℂ T = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨v, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have mem {U : Set (ι → ℂ)} (hu : zeroLocus ℂ (vanishingIdeal ℂ U) = U)
      (h : vanishingIdeal ℂ U ≤ vanishingIdeal ℂ {v}) : v ∈ U := by
    rw [← hu]
    exact fun p hp => (mem_vanishingIdeal_singleton_iff v p).mp (h hp)
  exact Set.disjoint_left.mp hd (mem hs (le_sup_left.trans hle)) (mem ht (le_sup_right.trans hle))

/-- Polynomials specified separately on two disjoint cosets give a regular function on
    their union. The polynomials may use both matrix and inverse matrix entries. -/
theorem MatrixRegular.of_cosets (ha : Algebraic G) {g : ComplexGL n} (hg : g ∉ G)
    (he : ∀ x, x ∈ E ↔ x ∈ G ∨ x * g⁻¹ ∈ G) (f : E → ℂ)
    (p q : MvPolynomial (Bool × Fin n × Fin n) ℂ)
    (hp : ∀ x : E, x.val ∈ G → eval (matrixCoords x.val) p = f x)
    (hq : ∀ x : E, x.val * g⁻¹ ∈ G → eval (matrixCoords x.val) q = f x) :
    MatrixRegular E f := by
  have hd : Disjoint (matrixLocus (G : Set (ComplexGL n))) (matrixLocus {x | x * g⁻¹ ∈ G}) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    obtain rfl := matrixCoords_injective heq
    apply hg
    simpa using G.mul_mem (G.inv_mem (show y * g⁻¹ ∈ G from hy)) hx
  have hI := disjoint_ideals ha.locus (ha.locus_translate g) hd
  obtain ⟨a, ha', b, hb', hab⟩ := Submodule.mem_sup.mp (show (1 : MvPolynomial _ ℂ) ∈
    vanishingIdeal ℂ (matrixLocus (G : Set (ComplexGL n))) ⊔
      vanishingIdeal ℂ (matrixLocus {x | x * g⁻¹ ∈ G}) by rw [hI]; trivial)
  refine ⟨b * p + a * q, fun x => ?_⟩
  let v := matrixCoords x.val
  change eval v (b * p + a * q) = _
  have hab' : eval v a + eval v b = 1 := by rw [← map_add, hab, map_one]
  rw [map_add, map_mul, map_mul]
  rcases (he x.val).mp x.property with hx | hx
  · have hz : eval v a = 0 := ha' v ⟨x.val, hx, rfl⟩
    rw [hz, zero_add] at hab'
    rw [hz, hab', one_mul, zero_mul, add_zero]
    exact hp x hx
  · have hz : eval v b = 0 := hb' v ⟨x.val, hx, rfl⟩
    rw [hz, add_zero] at hab'
    rw [hz, hab', zero_mul, one_mul, zero_add]
    exact hq x hx

end Langlands.Stabilization.StandardModel
