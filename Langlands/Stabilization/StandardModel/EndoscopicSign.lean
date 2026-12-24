import Langlands.Stabilization.StandardModel.AdjointSign

/-! # The sign of the restricted adjoint representation -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage

universe u v w r f

namespace EndoscopicSign

/-- Matrix of a semisimple action in eigenvector coordinates. -/
structure Spectrum {n : ℕ} (s : ComplexGL n) where
  basis : ComplexGL n
  d : Fin n → ℂ
  diagonal : s.val * basis.val = basis.val * Matrix.diagonal d

/-- Determinant after translation by the negative identity. -/
def Determinant : Prop :=
  ∀ {n : ℕ} (s J : ComplexGL n), s.val.transpose * J.val * s.val = J.val →
    ∀ D : Spectrum s, (-s.val).det = (-1 : ℂ) ^ Fintype.card {i // D.d i = 1}

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    (R : RootNumbers A F)

/-- Coordinates of the multiplicity spaces selected by both minus conditions. -/
abbrev Coordinates := Σ k : R.minus, Fin (A.factor k.val).l

/-- The selected multiplicity spaces on the endoscopic side are the
one-eigenspaces in the corresponding ambient decomposition. Only the
resulting bijection of basis indices is needed. -/
structure Restriction {W' : Type w} [Group W'] {L' : MatrixLGroup W'} {P' : Type r} [Group P']
    {ψ' : ParameterImage L' P'} {A' : ψ'.AdjointBasis} (R' : RootNumbers A' F)
    (s : ψ.centralizer) where
  spectrum : ∀ k : R.minus, Spectrum ((A.factor k.val).lam s)
  fixed : Coordinates R' ≃ Σ k : R.minus, {i // (spectrum k).d i = 1}

end EndoscopicSign

open EndoscopicSign

/-- Arthur's endoscopic sign lemma for an ordinary parameter and the
fixed-space restriction of its adjoint representation. -/
def EndoscopicSignStatement : Prop := Determinant ∧
  ∀ (ha : AdjointSignStatement.{u,v,f}) (ha' : AdjointSignStatement.{w,r,f})
    {F : Type f} [Field F] [NumberField F]
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis} (R : RootNumbers A F)
    {W' : Type w} [Group W'] {L' : MatrixLGroup W'} {P' : Type r} [Group P']
    {ψ' : ParameterImage L' P'} {A' : ψ'.AdjointBasis} (R' : RootNumbers A' F)
    (s : ψ.centralizer), Restriction R R' s →
    (ha' R').1.exists.choose ψ'.s = (ha R).1.exists.choose (ψ.s * ψ.proj s)

end Langlands.Stabilization.StandardModel
