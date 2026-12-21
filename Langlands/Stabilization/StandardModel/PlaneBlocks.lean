import Langlands.Stabilization.StandardModel.CriticalComponents
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Isotropic coordinates for the critical orthogonal multiplicity spaces -/

noncomputable section
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization

universe u v i

namespace ParameterImage

variable {I : Type i} [Fintype I] (D : Signs I)

/-- A pair of isotropic vectors is scaled or exchanged. For a line the
second coordinate is an auxiliary fixed vector. -/
def multiplicityMatrix (z : {i // D.mult i = 2} → ℂˣ) (a : D.raw) (i : I) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : D.mult i = 2 then
    let t := z ⟨i, h⟩
    if a.val i = 0 then !![t.val, 0; 0, (t⁻¹).val] else !![0, t.val; (t⁻¹).val, 0]
  else !![if a.val i = 0 then 1 else -1, 0; 0, 1]

/-- Scalar minus identity on the multiplicity space, padded on a line. -/
def minusMatrix (i : I) : Matrix (Fin 2) (Fin 2) ℂ :=
  if D.mult i = 2 then -1 else !![-1, 0; 0, 1]

/-- Matrix form of the unbarred centralizer for orthogonal multiplicity
spaces of dimension one or two with the prescribed determinant constraint. -/
structure PlaneBlocks {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) where
  shape : ∀ i, D.good i ∧ (D.mult i = 1 ∨ D.mult i = 2)
  block : I → ψ.centralizer →* Matrix (Fin 2) (Fin 2) ℂ
  embedding : Topology.IsEmbedding (fun g i => block i g)
  matrices : Set.range (fun g i => block i g) = {f | ∃ z a, multiplicityMatrix D z a = f}
  minus : ∀ g, g.val = -1 ↔ ∀ i, block i g = minusMatrix D i
  fixed : ∀ g ∈ ψ.scalars, g.val = 1 ∨ g.val = -1

end ParameterImage
open ParameterImage

/-- Construct the determinant coordinates and the rotation homomorphism
from the multiplicity matrices, and identify their values block by block. -/
def PlaneBlocksStatement : Prop :=
  ∀ {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) {I : Type i} [Fintype I] {D : Signs I} (M : PlaneBlocks D ψ),
    Finite ψ.scalars ∧ ∃ (d : Determinants D ψ) (A : Rotations d),
      (∀ g i, (M.block i g).det = if (d.det g).toAdd.val i = 0 then 1 else -1) ∧
      ∀ z i, M.block i (A.rot z) = multiplicityMatrix D z 0 i

end Langlands.Stabilization.StandardModel
