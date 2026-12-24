import Langlands.Stabilization.StandardModel.AdjointSign
import Langlands.Stabilization.StandardModel.WeylWeights

/-! # The spectral sign in dual bases of opposite root spaces -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Parameter ParameterImage

universe u v f

namespace SpectralSign

/-- Pair the two summands in dual bases. -/
def pairing (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- For each pair one of the two columns lands in the positive subspace.
`S` selects the pairs for which this is the negative column. -/
structure Action {m : ℕ} (S : Finset (Fin m))
    (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) : Prop where
  preserves : T.transpose * pairing m * T = pairing m
  positive : ∀ i j, j ∉ S → T (.inr i) (.inl j) = 0
  negative : ∀ i j, j ∈ S → T (.inr i) (.inr j) = 0

def Determinant : Prop := ∀ {m : ℕ} (S : Finset (Fin m))
    (T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ),
  Action S T → T.det = (-1 : ℂ) ^ S.card

variable {ι : Type} [Fintype ι]

/-- Positive relative roots carried to negative ones by the Weyl element. -/
def inversions (Φ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) : Finset (ι → ℤ) :=
  Φ.filter fun α => -(w.mulVec α) ∈ Φ

/-- Weight decomposition of one selected multiplicity space. In the new
basis the normalizer acts on weight zero and pairs of opposite weights. -/
structure Splitting (Φ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) {l : ℕ} (g : ComplexGL l) where
  z : ℕ
  m : ℕ
  weight : Fin m → ι → ℤ
  positive : ∀ i, weight i ∈ Φ
  e : (Fin z ⊕ (Fin m ⊕ Fin m)) ≃ Fin l
  B : Matrix (Fin z ⊕ (Fin m ⊕ Fin m)) (Fin z ⊕ (Fin m ⊕ Fin m)) ℂ
  nonsingular : B.det ≠ 0
  levi : Matrix (Fin z) (Fin z) ℂ
  roots : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ
  decomposition : g.val.submatrix e e * B = B * Matrix.fromBlocks levi 0 0 roots
  action : Action (Finset.univ.filter fun i => weight i ∈ inversions Φ w) roots

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis} {F : Type f} [Field F] [NumberField F]
    (R : RootNumbers A F) (s : ψ.centralizer) (Φ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ)

/-- The selected adjoint multiplicity spaces, in weight coordinates. -/
abbrev Family := ∀ k : R.minus, Splitting Φ w ((A.factor k.val).lam s)

variable {R s Φ w} (D : Family R s Φ w)

/-- Multiplicity of the root in the selected spaces. -/
def mult (α : ι → ℤ) : ℕ :=
  ∑ k : R.minus, (Finset.univ.filter fun i => (D k).weight i = α).card

/-- Extension of the Levi sign by the determinant on weight zero. -/
def leviSign : ℂ := ∏ k : R.minus, (D k).levi.det

end SpectralSign

open SpectralSign

/-- Arthur's spectral sign comparison from the root expansion of the
normalizing factor, in the ordinary case. -/
def SpectralSignStatement : Prop := Determinant ∧
  ∀ (ha : AdjointSignStatement.{u,v,f})
    {F : Type f} [Field F] [NumberField F] {W : Type u} [Group W] {L : MatrixLGroup W}
    {P : Type v} [Group P] {ψ : ParameterImage L P} {A : ψ.AdjointBasis}
    (R : RootNumbers A F) (s : ψ.centralizer) {ι : Type} [Fintype ι]
    (Φ Ψ : Finset (ι → ℤ)) (w : Matrix ι ι ℤ) (D : Family R s Φ w) (r : ℂ),
    r = (∏ α ∈ inversions Φ w, (-1 : ℂ) ^ mult D α) * (rootSign Ψ w : ℂ) →
    r * leviSign D = (((ha R).1.exists.choose (ψ.proj s) : ℤ) : ℂ) * (rootSign Ψ w : ℂ)

end Langlands.Stabilization.StandardModel
