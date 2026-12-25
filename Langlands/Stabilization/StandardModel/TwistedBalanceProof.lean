import Langlands.Stabilization.StandardModel.TwistedBalance

/-! # Comparing both sums at a common source test -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Langlands.Stabilization.Global TwistedBalance

universe u i w v

set_option maxHeartbeats 600000 in
theorem twistedBalance : TwistedBalanceStatement.{u,i,w,v} := by
  intro htw hfi h F _ _ K _ _ _ A N Z E W _ _ L a B P C' J φ M C R _ ψ T
    hsq hne hred hconn hs X
  have hw := ((htw h L ψ hsq hne hred hconn).2 T).2 X.weyl X.reps X.elliptic
  have hz : ∀ Y, HasSum (fun e => remainder J φ M e Y) 0 := by
    intro Y
    obtain ⟨f, hf⟩ := Y.property.2
    have ha : HasSum (fun e => B.iota e * stable J φ e (J.system.member e Y))
        (P.form id C φ f) :=
      (hs.full φ f (B.representatives J.datum J.ell J.σ Y) hf).2
    have hp : HasSum (fun e => B.iota e * predicted J φ M e (J.system.member e Y))
        (P.form id C φ f) := by
      have he := (hfi.1 h.constants X.weyl X.reps (X.op f) (X.endo f) (X.value f)
        (X.value f) (X.regular_value f) (X.elliptic_value f)).2.2 hw
      rw [sub_self, mul_zero] at he
      rw [X.spectral_eq, ← sub_eq_zero.mp he, ← X.endoscopic_eq f Y hf]
      apply hasSum_sum_of_ne_finset_zero
      intro e hout
      have hzero : J.system.member e Y = 0 := by
        by_contra hn
        exact hout (Y.property.1.mem_toFinset.mpr hn)
      rw [hzero, predicted]
      split
      · rw [map_zero, mul_zero]
      · have hst : stable J φ e 0 = 0 := map_zero (B.contribution P id C' φ e)
        rw [hst, mul_zero]
    have hsub := ha.sub hp
    rw [sub_self] at hsub
    exact hsub.congr_fun (fun e => mul_sub _ _ _)
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro e Y
    rw [difference, HeckeSystem.SimpleFamily.traced, dite_eq_left e.property, remainder,
      predicted, dite_eq_left e.property, mul_sub (B.iota e.val) ((distributions J φ M e).zeroR _)]
    rfl
  · intro e he Y
    rw [difference, HeckeSystem.SimpleFamily.traced, dite_eq_right he, remainder,
      predicted, dite_eq_right he, sub_self, mul_zero, sub_zero]
  · intro Y U hU
    have hd : HasSum (fun e => difference J φ M e Y) (∑ e ∈ U, difference J φ M e Y) :=
      hasSum_sum_of_ne_finset_zero hU
    have hall := hd.add (hz Y)
    rw [add_zero] at hall
    exact hall.congr_fun (fun e => (sub_add_cancel _ _).symm)

end Langlands.Stabilization.StandardModel
