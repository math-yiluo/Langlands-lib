import Langlands.Stabilization.StandardModel.EndoscopicSign
import Mathlib.LinearAlgebra.Semisimple

/-! # Spectra on the multiplicity factors of the adjoint action -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic ParameterImage EndoscopicSign
universe u v

/-- Semisimplicity passes to every multiplicity factor, irrespective of the
selection by root numbers. -/
def AdjointSpectrumStatement : Prop :=
  (∀ {n m : ℕ} (s : ComplexGL n) (t : ComplexGL m), Module.End.IsSemisimple (Matrix.toLin' s.val) →
    ∀ e : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, Function.Injective e →
    (∀ x, e (t.val.mulVec x) = s.val * e x * (s⁻¹).val) →
    Module.End.IsSemisimple (Matrix.toLin' t.val) ∧ Nonempty (Spectrum t)) ∧
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} (A : ψ.AdjointBasis) (s : ψ.centralizer),
    Module.End.IsSemisimple (Matrix.toLin' s.val.val) →
    ∀ k, Nonempty (Spectrum ((A.factor k).lam s))

end Langlands.Stabilization.StandardModel
