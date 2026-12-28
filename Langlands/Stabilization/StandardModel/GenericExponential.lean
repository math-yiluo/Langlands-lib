import Langlands.Stabilization.StandardModel.CentralToriCriterion
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Exponentials over the simultaneous polynomial nonvanishing locus. -/
noncomputable section
open scoped Classical Matrix.Norms.Operator
namespace Langlands.Stabilization.StandardModel.GenericExponential

open Endoscopy.Parameter Coefficient TangentExp CyclicCoordinates EigenvalueGroup
  LaurentImage MvPolynomial

variable {n d : ℕ} {G : Subgroup (ComplexGL n)}

def line (v : Points d) (z : ℂ) : Domain d :=
  (fun i => Units.mk0 (Complex.exp (z * Complex.log (v i))) (Complex.exp_ne_zero _),
    Multiplicative.ofAdd z)

theorem line_add (v : Points d) (z w : ℂ) : line v (z+w) = line v z * line v w := by
  refine Prod.ext (funext fun i => Units.ext ?_) rfl
  simp [line,add_mul,Complex.exp_add]

theorem line_zero (v : Points d) : line v 0 = 1 := by
  refine Prod.ext (funext fun i => Units.ext ?_) rfl
  simp [line]

theorem line_one (v : Points d) : line v 1 = (v,Multiplicative.ofAdd 1) := by
  refine Prod.ext (funext fun i => Units.ext ?_) rfl
  simp [line,Complex.exp_log]

theorem smooth (v : Points d) {f : Domain d → ℂ} (hf : f ∈ CyclicCoordinates.regular d) :
    Differentiable ℂ (fun z => f (line v z)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a,p⟩,rfl⟩ := hf
    change Differentiable ℂ (fun z => torusCharacter a (line v z).1 * p.eval z)
    refine Differentiable.mul ?_ p.differentiable
    unfold torusCharacter
    apply Differentiable.fun_finsetProd
    intro i _
    simp only [Units.val_zpow_eq_zpow_val]
    exact (Complex.differentiable_exp.comp (differentiable_id.mul_const
      (Complex.log (v i)))).zpow (Or.inl fun z => Complex.exp_ne_zero _)
  | zero => exact differentiable_const _
  | add _ _ _ _ h k => exact h.add k
  | smul _ _ _ h => exact (differentiable_const _).smul h

theorem exists_curve (ha : Algebraic G) {g : ComplexGL n} (hg : g ∈ G)
    (ht : ∀ i, eval (matrixCoords g) (equation n i) ≠ 0) :
    ∃ V, Tangent G V ∧ curve V 1 = g := by
  obtain ⟨D⟩ := chart (fg g) (free g ht)
  obtain ⟨L⟩ := ExponentialPolynomials.logarithms (fg g) (free g ht)
  obtain ⟨ρ,he,hg',hρ⟩ := extend D ha L hg (covered g)
  let f (z : ℂ) := ρ (line D.point z)
  have h0 : f 0 = 1 := by simp [f,line_zero]
  have hm (z w) : f (z+w) = f z * f w := by simp [f,line_add]
  let V := Matrix.of fun i j => deriv (fun z => (f z).val i j) 0
  have hd : HasDerivAt (fun z => (f z).val) V 0 :=
    ExponentialQuotient.deriv_entries fun i j => (smooth D.point (hρ i j) 0).hasDerivAt
  have hv : Tangent G V :=
    tangent_of_deriv (f := fun z => ⟨f z,hg' _⟩) (Subtype.ext h0) hd
  refine ⟨V,hv,?_⟩
  rw [← ExponentialQuotient.unique f h0 hm hd]
  simpa only [f,line_one,generator] using he

theorem dense (ha : Algebraic G) (hc : neutral G = G) {S : Set (ComplexGL n)}
    (hs : IsClosed S) (h : ∀ V, Tangent G V → curve V 1 ∈ S) : (G : Set _) ⊆ S := by
  apply ProjectionDeterminants.dense ha hc hs
  intro g hg ht
  obtain ⟨V,hv,rfl⟩ := exists_curve ha hg ht
  exact h V hv

theorem polynomial (ha : Algebraic G) (hc : neutral G = G) {S : Set (ComplexGL n)}
    (h1 : 1 ∈ S) (hs : ∀ V, Tangent G V → Stable S V)
    {p : Pol n} (hp : ∀ g ∈ S, eval (vec g.val) p = 0) :
    ∀ g ∈ G, eval (vec g.val) p = 0 := by
  have h : Continuous (fun g : ComplexGL n => eval (vec g.val) p) := by
    apply (MvPolynomial.continuous_eval p).comp
    exact continuous_pi fun ij =>
      (Units.continuous_val (M := Mat n)).matrix_elem ij.1 ij.2
  exact fun _ hg => dense ha hc (isClosed_eq h continuous_const)
    (fun V hv => (hs V hv).zero h1 hp 1) hg

end Langlands.Stabilization.StandardModel.GenericExponential
