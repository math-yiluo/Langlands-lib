import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.AdelicLocalInclusion
import Langlands.Representation.Unitary.IntegratedOperator

/-! # Local support and invariance of factorizable adelic tests -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis

namespace Langlands.TraceFormula

variable (K : Type u) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints K G

/-- A factor at a named place bounds the projected support. Left invariance
under the distinguished subgroup there lifts to the adelic function, both
for named factors and for unit tails. -/
def AdelicFactorizationLocalControlStatement : Prop :=
  ∀ (S : Finset (Place K)) (f : A → ℂ)
    (fLocal : (p : Place K) → PlaceGroupPoints K G p → ℂ)
    (U : (p : Place K) → Subgroup (PlaceGroupPoints K G p)),
    IsAdelicFactorization K S fLocal U f →
    (∀ p ∈ S, ∀ g ∈ tsupport f, atPlace K G p g ∈ tsupport (fLocal p)) ∧
    ∀ p : Place K, (p ∈ S → ∀ k ∈ U p, ∀ x, fLocal p (k * x) = fLocal p x) →
      ∀ k ∈ U p, ∀ g, f (ofPlace K G p k * g) = f g

theorem adelicFactorizationLocalControl : AdelicFactorizationLocalControlStatement K G := by
  classical
  intro S f fLocal U hf
  let tail : Set A := {g | ∀ p ∉ S, atPlace K G p g ∈ U p}
  constructor
  · intro p hp
    change tsupport f ⊆ (atPlace K G p) ⁻¹' tsupport (fLocal p)
    apply closure_minimal _ ((isClosed_tsupport _).preimage (atPlace K G p).continuous)
    intro g hg
    apply subset_tsupport
    intro hzero
    apply hg
    rw [hf g]
    change tail.indicator (fun x => ∏ q ∈ S, fLocal q (atPlace K G q x)) g = 0
    by_cases ht : g ∈ tail
    · rw [Set.indicator_of_mem ht]
      exact Finset.prod_eq_zero hp hzero
    · exact Set.indicator_of_notMem ht _
  · intro p hp k hk g
    let a := ofPlace K G p k
    have ha (q : Place K) : atPlace K G q a ∈ U q := by
      by_cases hq : q = p
      · subst q
        simpa only [a, atPlace_ofPlace_same] using hk
      · rw [show atPlace K G q a = 1 from atPlace_ofPlace_of_ne K G p q hq k]
        exact (U q).one_mem
    have htail : a * g ∈ tail ↔ g ∈ tail := by
      change (∀ q ∉ S, atPlace K G q (a * g) ∈ U q) ↔ ∀ q ∉ S, atPlace K G q g ∈ U q
      simp only [map_mul, (U _).mul_mem_cancel_left (ha _)]
    rw [hf (a * g), hf g]
    change tail.indicator (fun x => ∏ q ∈ S, fLocal q (atPlace K G q x)) (a * g) =
      tail.indicator (fun x => ∏ q ∈ S, fLocal q (atPlace K G q x)) g
    by_cases ht : g ∈ tail
    · rw [Set.indicator_of_mem (htail.mpr ht), Set.indicator_of_mem ht]
      apply Finset.prod_congr rfl
      intro q hq
      by_cases hqp : q = p
      · subst q
        rw [map_mul, show atPlace K G p a = k from atPlace_ofPlace_same K G p k]
        exact hp hq k hk _
      · rw [map_mul, show atPlace K G q a = 1 from atPlace_ofPlace_of_ne K G p q hqp k, one_mul]
    · rw [Set.indicator_of_notMem (htail.not.mpr ht), Set.indicator_of_notMem ht]

section IntegratedAction

variable {B : Type u} [Group B] [MeasurableSpace B] [MeasurableMul B]
  {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (m : Measure B) [m.IsMulLeftInvariant]
  (π : B →* (H →L[ℂ] H)) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun a => π a x) m)
  (f : B → ℂ) (hf : Integrable f m)

/-- A one-sided invariant test has integrated image fixed by that translation. -/
theorem integratedIsometricAction_leftFixed (k : B) (hk : ∀ g, f (k * g) = f g) (x : H) :
    π k (integratedIsometricAction m π hn hm f hf x) = integratedIsometricAction m π hn hm f hf x := by
  change π k (∫ g, f g • π g x ∂m) = ∫ g, f g • π g x ∂m
  rw [← (π k).integral_comp_comm (isometricActionIntegrand_integrable m π hn hm f hf x)]
  calc
    (∫ g, π k (f g • π g x) ∂m) = ∫ g, f (k * g) • π (k * g) x ∂m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => by
        change π k (f g • π g x) = f (k * g) • π (k * g) x
        rw [map_smul, hk g, map_mul]
        rfl
    _ = _ := integral_mul_left_eq_self (fun g => f g • π g x) k

end IntegratedAction

end Langlands.TraceFormula
