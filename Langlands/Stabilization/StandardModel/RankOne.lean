import Langlands.Stabilization.StandardModel.CriticalComponents

/-! # The rank-one block of an exceptional parameter -/

noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Coefficient

universe u v

/-- Matrix coordinates for the simply connected or adjoint rank-one factor.
The four polynomial functions on the image reconstruct it on the big cell,
with a common denominator cleared in `recover`. -/
structure RankOneBlock {n : ℕ} (G : Subgroup (ComplexGL n)) where
  cover : SL₂ →* ComplexGL n
  image : cover.range = neutral G
  signs : ∀ g ∈ G, ∃ s ∈ Component G g, ∀ x, s * cover x = cover x * s
  e : ℕ
  degree : e = 1 ∨ e = 2
  read : Fin 4 → MvPolynomial (Fin n × Fin n) ℂ
  entries : ∀ x : SL₂, (fun k => MvPolynomial.eval
      (fun ij => (cover x).val ij.1 ij.2) (read k)) =
    ![x 0 0 ^ e, x 1 1 ^ e, x 0 0 ^ (e - 1) * x 0 1, x 0 0 ^ (e - 1) * x 1 0]
  power : ℕ
  write : Fin n → Fin n → MvPolynomial (Fin 4) ℂ
  recover : ∀ (x : SL₂) i j,
    MvPolynomial.eval ![x 0 0 ^ e, x 1 1 ^ e, x 0 0 ^ (e - 1) * x 0 1,
      x 0 0 ^ (e - 1) * x 1 0] (write i j) = (x 0 0 ^ e) ^ power * (cover x).val i j

/-- The Weyl fibre over each component, and the resulting spectral and endoscopic
coefficients of the barred parameter centralizer. -/
def RankOneStatement : Prop :=
  (∀ {n : ℕ} (G : Subgroup (ComplexGL n)) (M : RankOneBlock G) (g : ComplexGL n), g ∈ G →
    ∃ D : WeylFibre G (Component G g), D.base.chart.rank = 1 ∧ D.base.positive.card = 1 ∧
      Nat.card D.W = 2 ∧ (∃! w, (D.action w - 1).det ≠ 0) ∧
      (∀ w, (D.action w - 1).det ≠ 0 → rootSign D.base.positive (D.action w) = -1 ∧
        (D.action w - 1).det.natAbs = 2) ∧
      iWeight D = (rankOneWeight (3 - M.e) : ℝ) ∧ iWeight D = -1 / 4) ∧
  ∀ (h : SigmaStatement) {W : Type u} [Group W] {P : Type v} [Group P]
    {L : MatrixLGroup W} (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (_ : RankOneBlock B.group), ψ.ellipticSet B = Set.univ ∧
    ∀ x : B.Components, B.iPsi h.1 x = -1 / 4 ∧ B.ePsi h.1 h.constants x = -1 / 4

end Langlands.Stabilization.StandardModel
