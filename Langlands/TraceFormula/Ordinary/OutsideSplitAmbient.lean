import Langlands.TraceFormula.Ordinary.OutsideUnordered
import Langlands.TraceFormula.Ordinary.OutsideSplitTwist

/-! The split rank-one outside coefficient descends to the ambient Frobenius classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.GMFamily Langlands.Global Langlands.Stabilization.Global
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data.SL2EllipticTorus
open scoped ComplexConjugate RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- The image of a split torus parameter in the ambient dual group. -/
def ambientLift (t : ℂˣ) : FrobeniusLift (lgroup UnramifiedWeil) :=
  ⟨torus t, ⟨torus_mem t, trivial⟩, (lift t).property.2⟩

def ambientClass (c : FrobeniusClass levi) : FrobeniusClass (lgroup UnramifiedWeil) :=
  Quotient.mk _ (ambientLift (parameter.symm c))

theorem ambientClass_parameter (t : ℂˣ) :
    ambientClass (parameter t) = Quotient.mk _ (ambientLift t) := by
  rw [ambientClass, Equiv.symm_apply_apply]

theorem ambientClass_reflection (c : FrobeniusClass levi) :
    ambientClass (reflection c) = ambientClass c := by
  obtain ⟨t, rfl⟩ := parameter.surjective c
  rw [reflection_parameter, ambientClass_parameter, ambientClass_parameter]
  symm
  apply Quotient.sound
  refine ⟨⟨weyl, weyl_mem, trivial⟩, ?_⟩
  change weyl * torus t = torus t⁻¹ * weyl
  rw [← weyl_conj_torus, inv_mul_cancel_right]

theorem trace_torus (t : ℂˣ) :
    Matrix.trace (torus t).val = (t : ℂ) + 1 + ((t : ℂ)⁻¹) := by
  simp [Matrix.trace, Fin.sum_univ_three, torus_val, torusMatrix]

theorem parameter_eq_of_trace {t s : ℂˣ}
    (he : Matrix.trace (torus t).val = Matrix.trace (torus s).val) :
    t = s ∨ t = s⁻¹ := by
  rw [trace_torus, trace_torus] at he
  have h : ((t : ℂ) - s) * ((t : ℂ) - (s : ℂ)⁻¹) = 0 := by
    calc
      _ = (t : ℂ) * (((t : ℂ) + 1 + (t : ℂ)⁻¹) - ((s : ℂ) + 1 + (s : ℂ)⁻¹)) := by
        field_simp
        ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (Units.ext (sub_eq_zero.mp h))
  · right
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    exact sub_eq_zero.mp h

theorem ambientClass_eq_iff (c d : FrobeniusClass levi) :
    ambientClass c = ambientClass d ↔ c = d ∨ c = reflection d := by
  constructor
  · obtain ⟨t, rfl⟩ := parameter.surjective c
    obtain ⟨s, rfl⟩ := parameter.surjective d
    rw [ambientClass_parameter, ambientClass_parameter, reflection_parameter,
      parameter.injective.eq_iff, parameter.injective.eq_iff]
    intro h
    obtain ⟨u, hu⟩ := Quotient.exact h
    let w : ComplexGL 3 := u.val
    change w * torus t = torus s * w at hu
    apply parameter_eq_of_trace
    have hc : w * torus t * w⁻¹ = torus s := by rw [hu, mul_inv_cancel_right]
    rw [← hc, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · rintro (rfl | rfl)
    · rfl
    · exact ambientClass_reflection _

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}

private theorem block_eq {p q : (spectrum K).Family V} (D : Satake.Weight (spectrum K))
    {v : FinitePlace K} (hv : v ∉ V) (he : p.value v hv = q.value v hv) :
    Satake.block D p v = Satake.block D q v := by
  have h : (Satake.block D p v).poly = (Satake.block D q v).poly := by
    rw [Satake.block_poly _ _ hv, Satake.block_poly _ _ hv, he]
  change Satake.denominator D p v = Satake.denominator D q v at h
  unfold Satake.block
  congr

variable (χ : HeckeCharacter K) (h : ramified χ ⊆ V) (ψ : HeckeCharacter K) (g : ramified ψ ⊆ V)

theorem paired_eq_of_ambient (hu : χ.IsUnitary) (β : chamber)
    {v : FinitePlace K} (hv : v ∉ V)
    (he : ambientClass ((family ψ V g).value v hv) = ambientClass ((family χ V h).value v hv))
    (z : ℂ) :
    (Satake.block (upperWeight K β) (family ψ V g) v).paired z =
      (Satake.block (upperWeight K β) (family χ V h) v).paired z := by
  rcases (ambientClass_eq_iff _ _).mp he with he | he
  · rw [block_eq _ hv he]
  · have hi : ramified χ⁻¹ ⊆ V := by rw [ramified_inv]; exact h
    rw [← family_inv χ h hi v hv] at he
    rw [block_eq _ hv he, EulerBlock.paired, conjugateFactors χ h hi hu β v hv,
      conjugateFactors χ h hi hu β v hv, starRingEnd_self_apply, starRingEnd_self_apply,
      mul_comm, EulerBlock.paired]

theorem coefficient_eq_of_ambient (hu : χ.IsUnitary) {L : Submodule ℝ ℝ}
    (hL : L ∈ leviSpaces roots axis) (x y : ↥(axis ⊓ Lᗮ))
    (he : ∀ v (hv : v ∉ V),
      ambientClass ((twistedFamily ψ g y).value v hv) =
        ambientClass ((twistedFamily χ h x).value v hv)) :
    coefficient ψ g L y = coefficient χ h L x := by
  rw [← coefficient_at_zero ψ g hL y, ← coefficient_at_zero χ h hL x]
  exact Satake.r_paired_zero roots axis L (order _ (twist_good ψ g y)) (order _ (twist_good χ h x))
    (fun β => ⟨rfl, fun v hv => paired_eq_of_ambient _ (twist_good χ h x) _
      (twist_good ψ g y) (twist_unitary χ hu x) β hv (he v hv)⟩)

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
