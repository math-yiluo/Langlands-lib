import Langlands.TraceFormula.Ordinary.RationalUnitary
import Langlands.TraceFormula.Ordinary.NormalizedRay

/-! # Products of finite normalized intertwining blocks -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Kronecker

namespace Langlands.TraceFormula.Ordinary

variable {X Y ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {p : X → Y}

/-- The center at every twist is unitary, and each entry admits analytic
control along the ray. The two bases of the block can be different. -/
structure UnitaryBlock (p : X → Y) (A : X → ℝ → Matrix ι ι ℂ) : Prop where
  controlled : MatrixRay p A
  unitary : ∀ x, A x 0 ∈ Matrix.unitaryGroup ι ℂ

namespace UnitaryBlock

theorem fixed (p : X → Y) {B : Matrix ι ι ℂ} (h : B ∈ Matrix.unitaryGroup ι ℂ) :
    UnitaryBlock p (fun _ _ => B) := ⟨MatrixRay.const p B, fun _ => h⟩

theorem additive {B : Matrix ι ι (RatFunc ℂ)} (h : RationalUnitary B (Set.range Complex.ofReal))
    {u : X → ℝ} (hu : Measurable u) (hb : PolynomialBound p u) (d : ℝ) :
    UnitaryBlock p (fun x t => rationalMatrix B ((u x : ℂ) + (t : ℂ) * d)) := by
  refine ⟨h.additive (fun t => ⟨t, rfl⟩) hu hb d, fun x => h.unitary ?_⟩
  exact ⟨u x, by simp⟩

theorem affine [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {B : Matrix ι ι (RatFunc ℂ)} (h : RationalUnitary B (Set.range Complex.ofReal))
    (hp : Measurable p) (ℓ : Y →L[ℝ] ℝ) (b d : ℝ) :
    UnitaryBlock p (fun x t =>
      rationalMatrix B (((b + ℓ (p x) : ℝ) : ℂ) + (t : ℂ) * d)) := by
  have hb : PolynomialBound p (fun x => ℓ (p x)) := by
    refine ⟨1, ‖ℓ‖, fun x => ?_⟩
    rw [pow_one]
    exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  exact additive h (measurable_const.add (ℓ.continuous.measurable.comp hp))
    ((PolynomialBound.const p b).add hb) d

theorem multiplicative (p : X → Y) {B : Matrix ι ι (RatFunc ℂ)}
    (h : RationalUnitary B {z | ‖z‖ = 1}) {u : X → ℂ} (hu : Measurable u)
    (hb : ∀ x, ‖u x‖ = 1) (c : ℂ) :
    UnitaryBlock p (fun x t => rationalMatrix B (u x * Complex.exp (t * c))) := by
  refine ⟨h.multiplicative (fun _ hz => hz) p hu hb c, fun x => h.unitary ?_⟩
  simp [hb]

variable {A B : X → ℝ → Matrix ι ι ℂ} {C : X → ℝ → Matrix κ κ ℂ}

theorem mul (ha : UnitaryBlock p A) (hb : UnitaryBlock p B) :
    UnitaryBlock p (fun x t => A x t * B x t) :=
  ⟨ha.controlled.mul hb.controlled, fun x =>
    (Matrix.unitaryGroup ι ℂ).mul_mem (ha.unitary x) (hb.unitary x)⟩

theorem product (l : List (X → ℝ → Matrix ι ι ℂ)) (h : ∀ a ∈ l, UnitaryBlock p a) :
    UnitaryBlock p (fun x t => (l.map (fun a => a x t)).prod) := by
  refine ⟨MatrixRay.list_prod l (fun a ha => (h a ha).controlled), fun x => ?_⟩
  apply list_prod_mem
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact (h b hb).unitary x

theorem tensor (ha : UnitaryBlock p A) (hc : UnitaryBlock p C) :
    UnitaryBlock p (fun x t => A x t ⊗ₖ C x t) := by
  refine ⟨fun i j => ?_, fun x => Matrix.kronecker_mem_unitary (ha.unitary x) (hc.unitary x)⟩
  exact ⟨(ha.controlled i.1 j.1).some.mul (hc.controlled i.2 j.2).some⟩

theorem reindex (ha : UnitaryBlock p A) (e f : κ ≃ ι) :
    UnitaryBlock p (fun x t => (A x t).submatrix e f) :=
  ⟨fun i j => ha.controlled (e i) (f j), fun x =>
    Matrix.submatrix_equiv_mem_unitary.mpr (ha.unitary x)⟩

/-- The determinant is a controlled scalar of unit modulus at each center. -/
theorem det (ha : UnitaryBlock p A) :
    Nonempty (RayControl p (fun x t => (A x t).det)) ∧ ∀ x, ‖(A x 0).det‖ = 1 := by
  refine ⟨ha.controlled.det, fun x => ?_⟩
  have h := congrArg norm (Matrix.det_of_mem_unitary (ha.unitary x)).1
  rw [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg (A x 0).det]

def observe {n : ℕ} {V : X → ℝ → Matrix (Fin n) (Fin n) ℂ} (h : UnitaryBlock p V)
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) : ChamberSplitting.FiniteRatio p :=
  ⟨n, V, h.controlled, h.unitary, L⟩

end UnitaryBlock
end Langlands.TraceFormula.Ordinary
