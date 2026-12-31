import Langlands.TraceFormula.Ordinary.RationalRay
import Langlands.TraceFormula.Ordinary.MatrixRay
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary

/-! # Removing poles from generically unitary rational matrices -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.TraceFormula.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation after cancellation in each entry. -/
def rationalMatrix (A : Matrix ι ι (RatFunc ℂ)) (z : ℂ) : Matrix ι ι ℂ :=
  A.map fun r => r.num.eval z / r.denom.eval z

/-- Every center is a limit of regular parameters where the matrix is unitary. -/
def RationalUnitary (A : Matrix ι ι (RatFunc ℂ)) (s : Set ℂ) : Prop :=
  s ⊆ closure {z : ℂ | (∀ i j, (A i j).denom.eval z ≠ 0) ∧
    rationalMatrix A z ∈ Matrix.unitaryGroup ι ℂ}

namespace RationalUnitary

variable {A : Matrix ι ι (RatFunc ℂ)} {s : Set ℂ} (h : RationalUnitary A s)
include h

theorem norm_le (i j : ι) {z : ℂ} (hz : z ∈ s) :
    ‖(A i j).num.eval z‖ ≤ ‖(A i j).denom.eval z‖ := by
  refine closure_minimal ?_ (isClosed_le (A i j).num.continuous.norm
    (A i j).denom.continuous.norm) (h hz)
  intro w hw
  have hb := entry_norm_bound_of_unitary hw.2 i j
  change ‖(A i j).num.eval w / (A i j).denom.eval w‖ ≤ 1 at hb
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hw.1 i j)), one_mul] at hb
  exact hb

theorem regular (i j : ι) {z : ℂ} (hz : z ∈ s) : (A i j).denom.eval z ≠ 0 := by
  intro he
  have hb := h.norm_le i j hz
  rw [he, norm_zero, norm_le_zero_iff] at hb
  have hc := Polynomial.aeval_ne_zero_of_isCoprime (A i j).isCoprime_num_denom z
  simp [Polynomial.coe_aeval_eq_eval, hb, he] at hc

theorem continuousAt {z : ℂ} (hz : z ∈ s) : ContinuousAt (rationalMatrix A) z :=
  continuousAt_pi' fun i => continuousAt_pi' fun j =>
    (A i j).num.continuousAt.div (A i j).denom.continuousAt (h.regular i j hz)

theorem unitary {z : ℂ} (hz : z ∈ s) : rationalMatrix A z ∈ Matrix.unitaryGroup ι ℂ := by
  have hc : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := isClosed_unitary
  have hu := (h.continuousAt hz).continuousWithinAt.mem_closure (h hz)
    (t := (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) (fun _ hw => hw.2)
  rwa [hc.closure_eq] at hu

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}

theorem onRay (hs : IsClosed s) {f : X → ℝ → ℂ} (D : RayControl p f)
    (hf : ∀ x, f x 0 ∈ s) : MatrixRay p (fun x t => rationalMatrix A (f x t)) :=
  fun i j => ⟨D.rational (A i j).num (A i j).denom hs hf (fun _ hz => h.regular i j hz)⟩

theorem additive (hline : ∀ u : ℝ, (u : ℂ) ∈ s) {u : X → ℝ}
    (hu : Measurable u) (hb : PolynomialBound p u) (d : ℝ) :
    MatrixRay p (fun x t => rationalMatrix A ((u x : ℂ) + (t : ℂ) * d)) :=
  fun i j => ⟨RayControl.additive hu hb d (A i j).num (A i j).denom
    (fun t => h.regular i j (hline t))⟩

theorem multiplicative (hcircle : ∀ z : ℂ, ‖z‖ = 1 → z ∈ s) (p : X → Y) {u : X → ℂ}
    (hu : Measurable u) (hb : ∀ x, ‖u x‖ = 1) (c : ℂ) :
    MatrixRay p (fun x t => rationalMatrix A (u x * Complex.exp (t * c))) :=
  fun i j => ⟨RayControl.multiplicative p hu hb c (A i j).num (A i j).denom
    (fun z hz => h.regular i j (hcircle z hz))⟩

end RationalUnitary
end Langlands.TraceFormula.Ordinary
