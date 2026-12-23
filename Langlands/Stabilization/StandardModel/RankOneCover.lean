import Langlands.Stabilization.StandardModel.RankOne

/-! # From the unbarred multiplicity factor to arbitrary central quotients -/

noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

/-- A central cover of the connected multiplicity group, with commuting
representatives in all components of the unbarred group. -/
structure RankOneCover {n : ℕ} (S : Subgroup (ComplexGL n)) where
  map : SL₂ →* S
  central : map.ker ≤ Subgroup.center SL₂
  image : map.range = Subgroup.connectedComponentOfOne S
  regular : ∀ i j, ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ,
    ∀ x : SL₂, MvPolynomial.eval (entries x) p = (map x).val.val i j
  signs : ∀ g : S, ∃ s : S, s * g⁻¹ ∈ map.range ∧ ∀ x, s * map x = map x * s

/-- The quotient coordinates needed for the rank-one calculation exist in
any barred matrix realization. The degree detects the central sign. -/
def RankOneCoverStatement : Prop :=
  ∀ {n : ℕ} {S Z : Subgroup (ComplexGL n)} (M : RankOneCover S) (B : Barred S Z),
    ∃ R : RankOneBlock B.group,
      (∀ x, R.cover x = (B.proj (M.map x)).val) ∧ (R.e = 2 ↔ (M.map (-1)).val ∈ Z)

end Langlands.Stabilization.StandardModel
