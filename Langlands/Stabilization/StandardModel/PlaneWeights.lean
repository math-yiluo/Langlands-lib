import Langlands.Stabilization.StandardModel.CriticalComponents

/-! # The coefficients of the orthogonal planes in the barred centralizer -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open MokComponents ParameterImage Coefficient

universe u v i

/-- Arthur (5.2.4), (5.2.14) and Mok (6.2.6)–(6.2.8), in the coordinates of
the parameter component group. The unitary coefficient includes its order factor. -/
def PlaneWeightsStatement : Prop :=
  CriticalComponentsStatement.{u,v,i} → ComponentSignsStatement.{u,v,i} →
  TorusEllipticStatement.{i} → ∀ (h : SigmaStatement)
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) {I : Type i} [Fintype I] {D : Signs I} (d : Determinants D ψ),
    ∃ ρ : D.raw →+ Additive ψ.Components, ReadsDeterminants d ρ ∧
    ∀ (B : Barred ψ.centralizer (fixedG L.untwisted)), Finite ψ.scalars → Rotations d →
      (∀ a, (ρ a).toMul ∈ ψ.ellipticSet B ↔ ∀ i, D.mult i = 2 → a.val i = 1) ∧
      (∀ y : ψ.Components, let x := ψ.barredEquiv B y
        B.iPsi h.1 x = (if y ∈ ψ.ellipticSet B then 1 / 2 ^ Nat.card {i // D.mult i = 2} else 0) ∧
        B.ePsi h.1 h.constants x = (B.iPsi h.1 x : ℝ)) ∧
      (MokSignsStatement.{i,i} → WeylWeightsStatement →
        ∀ (q r : ℕ) (hq : q ≤ r) (tag : Fin r → I), D.MokLabels (odd1 q r) tag →
          (∀ i, D.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) →
          ∃ loc : Case1 q r ≃* ψ.Components, ReadsLabels ρ (odd1 q r) tag loc ∧
            ψ.ellipticSet B = ↑((ell1 q r).map loc.toEquiv.toEmbedding) ∧
            ∀ z, let x := ψ.barredEquiv B (loc z)
              B.iPsi h.1 x = torusWeight (doubleSigns hq z) ∧
              (Nat.card ψ.Components : ℚ)⁻¹ * B.iPsi h.1 x = unitaryWeight hq z)

end Langlands.Stabilization.StandardModel
