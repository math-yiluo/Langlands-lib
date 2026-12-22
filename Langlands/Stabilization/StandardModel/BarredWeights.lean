import Langlands.Stabilization.StandardModel.OuterStabilizer
import Langlands.Stabilization.StandardModel.PlaneWeights
import Langlands.Stabilization.StandardModel.PlaneBlocks
import Langlands.Stabilization.StandardModel.RankOne
import Langlands.Stabilization.StandardModel.CriticalCoefficients

/-! # The critical coefficients on actual barred components -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Coefficient Endoscopy Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
open Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization MokComponents ParameterImage

universe u v i

/-- Lift representatives act by inner automorphisms on the dual group.
The second alternative exhibits the inner action by a matrix factorization. -/
def InnerLifts {W : Type u} [Group W] [TopologicalSpace W] {P : Type v} [Group P]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (ψ : ParameterImage (datumLGroup D) P) : Prop :=
  Subsingleton D.Out ∨ ∀ g ∈ stabilizingLifts D ψ, ∃ y ∈ D.dual,
    y⁻¹ * g ∈ Subgroup.centralizer (D.dual : Set (ComplexGL L.n))

/-- The coefficient with both the endoscopic and the lift multiplicity factors. -/
def HasBarredWeight {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F]
    [NumberField F] {P : Type v} [Group P] {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {D : EndoscopicDatum L a} (A : GlobalData F D) (ψ : ParameterImage (datumLGroup D) P)
    (B : Barred ψ.centralizer (fixedG (datumLGroup D).untwisted)) (h : SigmaStatement) (c : ℚ) : Prop :=
  ∀ x : ψ.Components, arthurCoefficient A * classicalConstant (outerStabilizer D ψ) ψ.Components *
      B.iPsi h.1 (ψ.barredEquiv B x) = if x ∈ ψ.ellipticSet B then c else 0

/-- Arthur (5.2.8), (5.2.12)–(5.2.14) and Mok (6.2.2), (6.2.10), with
the companion coefficient on the same side as the plane coefficient. -/
def BarredWeightsStatement : Prop :=
  CriticalCoefficientsStatement.{u,v} → KerOneStatement → Global.KappaOrdersStatement.{u} →
  ∀ (h : SigmaStatement) {W : Type u} [Group W] [TopologicalSpace W]
    {F : Type} [Field F] [NumberField F] {P : Type v} [Group P]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D), SimpleTwist A → ∀ (ψ : ParameterImage (datumLGroup D) P)
    (B : Barred ψ.centralizer (fixedG (datumLGroup D).untwisted)),
    (InnerLifts ψ → outerStabilizer D ψ = ⊥) ∧
    (PlaneWeightsStatement.{u,v,i} → CriticalComponentsStatement.{u,v,i} →
      ComponentSignsStatement.{u,v,i} → TorusEllipticStatement.{i} → PlaneBlocksStatement.{u,v,i} →
      ∀ {I : Type i} [Fintype I] {S : Signs I} (_ : PlaneBlocks S ψ),
        (let c : ℚ := 1 / (2 * Nat.card (outerStabilizer D ψ) * Nat.card ψ.Components) *
            (1 / 2 ^ Nat.card {j // S.mult j = 2})
         0 < c ∧ HasBarredWeight A ψ B h c) ∧
        (MokSignsStatement.{i,i} → WeylWeightsStatement → Subsingleton D.Out →
          ∀ (q r : ℕ), q ≤ r → ∀ tag : Fin r → I, S.MokLabels (odd1 q r) tag →
            (∀ j, S.mult j = 2 ↔ ∃ k, tag k = j ∧ k.val < q) →
            HasBarredWeight A ψ B h (1 / 2 ^ (q + r - tIndex q r + 1))) ∧
        (InnerLifts ψ → ∀ j : I, (∀ k, k = j) → S.mult j = 2 →
          (S.special = true → Even (S.dim j)) → Nat.card ψ.Components = 2 ∧
          (∃! x, x ∈ ψ.ellipticSet B) ∧ HasBarredWeight A ψ B h (1 / 8))) ∧
    (RankOneStatement.{u,v} → RankOneBlock B.group → InnerLifts ψ →
      neutral ψ.centralizer = ψ.centralizer → Subsingleton ψ.Components ∧
        ψ.ellipticSet B = Set.univ ∧ HasBarredWeight A ψ B h (-1 / 8))

end Langlands.Stabilization.StandardModel
