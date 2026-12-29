import Langlands.Stabilization.TwistedElliptic.MatrixTwist
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.BaseChange.TwistedCharacter.SemilinearDegeneration

/-! # Translation of a twisting matrix by its dual torus -/

noncomputable section

open Multiplicative

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus.MatrixTwist

open Elliptic Elliptic.GaloisTransfer Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}
  {n : ℕ} (P : T.MatrixTwist n)

/-- Left translation in the twisted torus preserves the action on the dual torus. -/
def translate (d : TorusDualPoints T.choice) : T.MatrixTwist n where
  j := P.j
  faithful := P.faithful
  diagonal := P.diagonal
  lift := P.j d * P.lift
  conjugates z := by
    calc
      _ = P.j d * (P.lift * P.j z * P.lift⁻¹) * (P.j d)⁻¹ := by group
      _ = _ := by
        rw [P.conjugates, ((Commute.all d (T.dualTwist z)).map P.j).eq, mul_inv_cancel_right]

theorem power_conjugation (m : ℕ) (z : TorusDualPoints T.choice) :
    P.lift ^ m * P.j z * (P.lift ^ m)⁻¹ =
      P.j (z.comp (T.twistX ^ m).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  induction m with
  | zero => rw [pow_zero, inv_one, one_mul, mul_one]; rfl
  | succ m ih =>
    calc
      _ = P.lift * (P.lift ^ m * P.j z * (P.lift ^ m)⁻¹) * P.lift⁻¹ := by
        rw [pow_succ' P.lift]
        group
      _ = _ := by rw [ih, P.conjugates, pow_succ]; rfl

theorem power_centralizes : ∃ m : ℕ, 0 < m ∧
    ∀ z, Commute (P.j z) (P.lift ^ m) := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp P.twist_finite
  refine ⟨m,hm,fun z => ?_⟩
  have h := P.power_conjugation m z
  rw [he] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

theorem power_translate (d : TorusDualPoints T.choice) (m : ℕ) :
    ∃ t, (P.translate d).lift ^ m = P.j t * P.lift ^ m := by
  change ∃ t, (P.j d * P.lift) ^ m = P.j t * P.lift ^ m
  induction m with
  | zero => exact ⟨1, by rw [map_one, one_mul, pow_zero, pow_zero]⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨d * T.dualTwist t,?_⟩
    rw [pow_succ', ht, map_mul, ← P.conjugates, pow_succ' P.lift]
    group

theorem torus_semisimple (z : TorusDualPoints T.choice) :
    Module.End.IsSemisimple (Matrix.toLin' (P.j z).val) := by
  obtain ⟨q,w,hq⟩ := P.diagonal
  apply (BaseChange.isSemisimple_toLin'_conj_iff q⁻¹ _).mp
  rw [inv_inv]
  change BaseChange.IsSemisimpleMatrix (q * P.j z * q⁻¹).val
  rw [hq]
  exact BaseChange.isSemisimple_toLin'_diagonal _

/-- No order assumption on the matrix is needed. A power acts trivially
on the torus, so the corresponding power of the translate is a commuting
product of semisimple matrices. -/
theorem translate_semisimple (d : TorusDualPoints T.choice)
    (hs : Module.End.IsSemisimple (Matrix.toLin' P.lift.val)) :
    Module.End.IsSemisimple (Matrix.toLin' (P.translate d).lift.val) := by
  obtain ⟨m,hm,hc⟩ := P.power_centralizes
  obtain ⟨t,ht⟩ := P.power_translate d m
  have h : Commute (P.j t).val (P.lift ^ m).val := congrArg Units.val (hc t).eq
  change Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (P.translate d).lift.val)
  apply BaseChange.isSemisimple_of_isUnit_of_pow
    ((P.translate d).lift.isUnit.map Matrix.toLinAlgEquiv') hm
  rw [← map_pow, ← Units.val_pow_eq_pow_val, ht, Units.val_mul, map_mul]
  apply Module.End.IsSemisimple.mul_of_commute (h.map Matrix.toLinAlgEquiv') (P.torus_semisimple t)
  rw [Units.val_pow_eq_pow_val, map_pow]
  exact hs.pow m

theorem translate_semisimple_iff (d : TorusDualPoints T.choice) :
    Module.End.IsSemisimple (Matrix.toLin' (P.translate d).lift.val) ↔
      Module.End.IsSemisimple (Matrix.toLin' P.lift.val) := by
  refine ⟨fun h => ?_, P.translate_semisimple d⟩
  have e := (P.translate d).translate_semisimple d⁻¹ h
  change Module.End.IsSemisimple (Matrix.toLin' (P.j d⁻¹ * (P.j d * P.lift)).val) at e
  rwa [map_inv P.j d, inv_mul_cancel_left] at e

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus.MatrixTwist
