import Langlands.TraceFormula.Ordinary.RayInverse
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Finite matrix operations on controlled ray germs -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Filter
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}
  {ι κ ν : Type*}

namespace RayControl

def freeze {f : X → ℝ → ℂ} (A : RayControl p f) : RayControl p (fun x _ => f x 0) where
  radius _ := 1
  pos _ := one_pos
  inverse := PolynomialBound.const _ _
  extension x _ := f x 0
  germ _ := EventuallyEq.rfl
  analytic _ := analyticOnNhd_const
  bound := A.bound
  growth := A.growth
  estimate x _ _ := A.center_le x
  value _ := A.value 0
  measurable _ := A.measurable 0
  agrees x := Eventually.of_forall (fun _ => (A.agrees x).eq_of_nhds)

theorem prod (s : Finset ι) (a : ι → X → ℝ → ℂ)
    (ha : ∀ i ∈ s, Nonempty (RayControl p (a i))) :
    Nonempty (RayControl p (fun x t => ∏ i ∈ s, a i x t)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (show Nonempty (RayControl p (fun _ _ => 1)) from ⟨const p 1⟩)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨(ha i (Finset.mem_insert_self _ _)).some.mul
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))).some⟩

end RayControl

/-- Each entry has a controlled ray germ. The disks may depend on both indices. -/
def MatrixRay {X Y ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    (p : X → Y) (A : X → ℝ → Matrix ι κ ℂ) : Prop :=
  ∀ i j, Nonempty (RayControl p (fun x t => A x t i j))

namespace MatrixRay

theorem const (p : X → Y) (A : Matrix ι κ ℂ) : MatrixRay p (fun _ _ => A) :=
  fun i j => ⟨RayControl.const p (A i j)⟩

theorem freeze {A : X → ℝ → Matrix ι κ ℂ} (ha : MatrixRay p A) :
    MatrixRay p (fun x _ => A x 0) :=
  fun i j => ⟨(ha i j).some.freeze⟩

theorem mul [Fintype κ] {A : X → ℝ → Matrix ι κ ℂ} {B : X → ℝ → Matrix κ ν ℂ}
    (ha : MatrixRay p A) (hb : MatrixRay p B) :
    MatrixRay p (fun x t => A x t * B x t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact RayControl.sum Finset.univ (fun k x t => A x t i k * B x t k j)
    (fun k _ => ⟨(ha i k).some.mul (hb k j).some⟩)

variable [Fintype ι] [DecidableEq ι] {A : X → ℝ → Matrix ι ι ℂ}

theorem list_prod (l : List (X → ℝ → Matrix ι ι ℂ)) (ha : ∀ a ∈ l, MatrixRay p a) :
    MatrixRay p (fun x t => (l.map (fun a => a x t)).prod) := by
  induction l with
  | nil => simpa using const p (1 : Matrix ι ι ℂ)
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (ha a (List.mem_cons_self ..)).mul (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)))

theorem det (ha : MatrixRay p A) :
    Nonempty (RayControl p (fun x t => (A x t).det)) := by
  simp_rw [Matrix.det_apply']
  refine RayControl.sum Finset.univ (fun σ x t =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A x t (σ i) i) ?_
  intro σ _
  exact ⟨(RayControl.const p _).mul
    (RayControl.prod Finset.univ (fun i x t => A x t (σ i) i) (fun i _ => ha (σ i) i)).some⟩

theorem adjugate (ha : MatrixRay p A) : MatrixRay p (fun x t => (A x t).adjugate) := by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply det (A := fun x t => (A x t).updateRow j (Pi.single i 1))
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact ⟨RayControl.const p _⟩
  · simp only [Matrix.updateRow_ne h]
    exact ha a b

theorem inv (ha : MatrixRay p A) (h : ∀ x, (A x 0).det ≠ 0)
    (hb : PolynomialBound p (fun x => (A x 0).det⁻¹)) :
    MatrixRay p (fun x t => (A x t)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ⟨(ha.det.some.inv h hb).mul (ha.adjugate i j).some⟩

theorem inv_unitary (ha : MatrixRay p A) (hu : ∀ x, A x 0 ∈ Matrix.unitaryGroup ι ℂ) :
    MatrixRay p (fun x t => (A x t)⁻¹) := by
  have he (x : X) : ‖(A x 0).det‖ = 1 := by
    have h := congrArg norm (Matrix.det_of_mem_unitary (hu x)).1
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (A x 0).det]
  apply ha.inv (fun x => norm_pos_iff.mp (by rw [he]; exact one_pos))
  exact ⟨0, 1, by simp [he]⟩

theorem ratio (ha : MatrixRay p A) (hu : ∀ x, A x 0 ∈ Matrix.unitaryGroup ι ℂ) :
    MatrixRay p (fun x t => (A x 0)⁻¹ * A x t) :=
  (ha.inv_unitary hu).freeze.mul ha

end MatrixRay
end Langlands.TraceFormula.Ordinary
