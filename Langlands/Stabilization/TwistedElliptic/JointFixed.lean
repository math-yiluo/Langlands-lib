import Langlands.Stabilization.TwistedElliptic.MarkedFixedRestriction
import Langlands.Stabilization.TwistedElliptic.PeriodElliptic
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof

/-! # Torsion on the dual torus fixed by the twist and Galois -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.AdelicLocalization TorusClass
  Endoscopy.LocalDuality TorusDual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- Evaluate a twist-invariant dual point on a twist sum. -/
theorem eval_twistSum (t : TorusDual.Points T.R.T) (ht : pull T.twistT.hom t = t)
    (n : ℕ) (x : Adelic.X T.R.T) : t (ofAdd (T.twistSum n x)) = t (ofAdd x) ^ n := by
  have h (k : ℕ) : t (ofAdd ((T.twistX ^ k) x)) = t (ofAdd x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', LinearEquiv.mul_apply, T.twistX_apply, ← pull_apply, ht, ih]
  rw [T.twistSum_apply, ofAdd_sum, map_prod]
  simp only [h, Finset.prod_const, Finset.card_range]

/-- The twist sum on the image of the covering torus factors through the fixed torus. -/
theorem twistSum_lift (n : ℕ) (hn : T.twistX ^ n = 1) (x : Adelic.X T.R.Tsc) :
    ∃ y : Lattice T.Usc, push T.R.r (push T.j y) = ofAdd (T.twistSum n (cocharacterMap T.R.r x)) := by
  have h (k : ℕ) : ∃ z : Adelic.X T.R.Tsc,
      cocharacterMap T.R.r z = (T.twistX ^ k) (cocharacterMap T.R.r x) := by
    induction k with
    | zero => exact ⟨x,rfl⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨cocharacterMap T.twistSc.hom z, ?_⟩
      rw [pow_succ', LinearEquiv.mul_apply, ← hz, ← cocharacterMap_comp, ← T.r_twist,
        cocharacterMap_comp]
      rfl
  choose z hz using h
  let v := ∑ k ∈ Finset.range n, z k
  have hv : cocharacterMap T.R.r v = T.twistSum n (cocharacterMap T.R.r x) := by
    unfold v
    rw [T.twistSum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => hz k
  have h0 : cocharacterMap (T.R.r ≫ T.R.v) v = 0 := by
    rw [cocharacterMap_comp, hv, T.twistSum_v n hn]
  obtain ⟨y,hy⟩ := (push_fixed_iff T (ofAdd v)).mp (congrArg ofAdd h0)
  exact ⟨y, by rw [hy]; exact congrArg ofAdd hv⟩

/-- Points of the full dual torus fixed by both actions. -/
def jointFixed : Subgroup (TorusDual.Points T.R.T) :=
  (pull T.twistT.hom).eqLocus (MonoidHom.id _) ⊓ fixedDual (Adelic.latticeAction T.R.T)

theorem mem_jointFixed (t : TorusDual.Points T.R.T) : t ∈ T.jointFixed ↔
    pull T.twistT.hom t = t ∧ t ∈ fixedDual (Adelic.latticeAction T.R.T) := Iff.rfl

/-- On the fixed covering torus the value factors through the finite coinvariants. -/
theorem fixed_eval_pow (t : TorusDual.Points T.R.T) (ht : t ∈ fixedDual (Adelic.latticeAction T.R.T))
    (y : Lattice T.Usc) : t (push T.R.r (push T.j y)) ^ Nat.card (Adelic.Quot T.Usc) = 1 := by
  let κ : T.DualPoint := ⟨pull T.j (pull T.R.r t), by
    intro σ x
    change t (ofAdd ((Adelic.latticeAction T.Usc σ x ≫ geomTorusMap T.j) ≫ geomTorusMap T.R.r)) = _
    rw [← latticeAction_comp, ← latticeAction_comp]
    exact ht σ _⟩
  change onCoinvariants (Adelic.latticeAction T.Usc) κ (Adelic.coinvariant T.Usc y) ^ _ = 1
  rw [← map_pow, pow_card_eq_one', map_one]

/-- A common exponent on the image of the simply connected covering torus. -/
theorem jointFixed_pow (n : ℕ) (hn : T.twistX ^ n = 1) {t : TorusDual.Points T.R.T}
    (ht : t ∈ T.jointFixed) (x : Lattice T.R.Tsc) :
    t (push T.R.r x) ^ (n * Nat.card (Adelic.Quot T.Usc)) = 1 := by
  obtain ⟨y,hy⟩ := T.twistSum_lift n hn x.toAdd
  have h := T.fixed_eval_pow t ht.2 y
  rw [hy, T.eval_twistSum t ht.1] at h
  rw [pow_mul]
  exact h

theorem jointFixed_exponent [NumberField F] (he : T.Elliptic) (hf : IsOfFinOrder T.twistX) :
    ∃ k : ℕ, 0 < k ∧ ∀ t ∈ T.jointFixed, ∀ x : Lattice T.R.Tsc, t (push T.R.r x) ^ k = 1 := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  exact ⟨_, Nat.mul_pos hn (T.card_pos geometricCharacter he), fun _ ht => T.jointFixed_pow n hp ht⟩

end EndoscopicTorus
end Langlands.Stabilization.TwistedElliptic
