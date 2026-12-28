import Langlands.Stabilization.StandardModel.ChartWeyl
import Langlands.Stabilization.StandardModel.FixedRankSign

/-! # Regular signs for a chart and a chamber-preserving twist -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ChartWeyl

open Endoscopy.Parameter Coefficient WeylCoordinates RootOrientations
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {Q : BasedTorus G}

def Regular (f : Aut Q) : Prop := ∀ x, f x = x → x = 0

theorem regular_iff (f : Aut Q) (M : Matrix (Fin Q.chart.rank) (Fin Q.chart.rank) ℤ)
    (hm : ∀ a, f a = M.mulVec a) : Regular (Q := Q) f ↔ (M-1).det ≠ 0 := by
  rw [Ne,← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Regular,hm,Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero]
  exact ⟨fun h ⟨x,hx,he⟩ => hx (h x he), fun h x he => by_contra fun hx => h ⟨x,hx,he⟩⟩

theorem finite_power {f : Aut Q} (h : IsOfFinOrder f) :
    ∃ k : ℕ, 0 < k ∧ f.toLinearMap^k = 1 := by
  obtain ⟨k,hk,hf⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine ⟨k,hk,LinearMap.ext fun x => ?_⟩
  rw [Module.End.pow_apply]
  change f^[k] x = x
  rw [← LinearEquiv.pow_apply,hf]; rfl

theorem regular_det {f : Aut Q} (hf : IsOfFinOrder f) (hr : Regular (Q := Q) f) :
    f.toLinearMap.det = (-1)^Q.chart.rank := by
  obtain ⟨k,hk,h⟩ := finite_power (Q := Q) hf
  simpa [RootOrientations.Lattice] using FixedRankSign.regular _ hk h hr

theorem chamber_sign (f : RootMap Q Q) (h : ∀ a ∈ Q.positive, f.e a ∈ Q.positive) :
    f.sign = 1 := by
  have he : Q.positive.filter (fun a => -f.e a ∈ Q.positive) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨v,_,hp⟩ := Q.chamber
    have hn := ((hp _).mp h₂).2
    simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_pos] at hn
    exact (not_lt_of_ge ((hp _).mp (h a h₁)).2.le) hn
  rw [Data.root_sign,he,Finset.card_empty,pow_zero]

namespace Data
variable (D : Data Q)

theorem finite_order {w : Aut Q} (hw : w ∈ reflectionGroup D.Φ) : IsOfFinOrder w := by
  let u : reflectionGroup D.Φ := ⟨w,hw⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (reflectionGroup D.Φ),Nat.card_pos,
    congrArg Subtype.val (pow_card_eq_one' (x := u))⟩

theorem regular_sign (w : Aut Q) (hw : w ∈ reflectionGroup D.Φ)
    (M : Matrix (Fin Q.chart.rank) (Fin Q.chart.rank) ℤ)
    (hm : ∀ a, w a = M.mulVec a) (hd : (M-1).det ≠ 0) :
    rootSign Q.positive M = (-1 : ℚ)^Q.chart.rank := by
  let f := D.asRootMap w hw
  rw [← f.sign_eq M hm,D.sign_det f hw,show f.e = w from rfl,regular_det (Q := Q) (D.finite_order hw)
    ((regular_iff w M hm).mpr hd)]
  norm_cast

theorem coset_sign (θ : RootMap Q Q) (hθ : IsOfFinOrder θ.e)
    (hp : ∀ a ∈ Q.positive, θ.e a ∈ Q.positive) (w : Aut Q) (hw : w ∈ reflectionGroup D.Φ)
    (hf : IsOfFinOrder (w * θ.e)) (M : Matrix (Fin Q.chart.rank) (Fin Q.chart.rank) ℤ)
    (hm : ∀ a, (w * θ.e) a = M.mulVec a) (hd : (M-1).det ≠ 0) :
    rootSign Q.positive M = (-1 : ℚ)^Module.finrank ℤ (LinearMap.ker (θ.e.toLinearMap - 1)) := by
  let f := D.asRootMap w hw
  rw [← (θ.trans f).sign_eq M hm,RootMap.sign_trans,chamber_sign θ hp,one_mul,D.sign_det f hw]
  obtain ⟨k,hk,h⟩ := finite_power (Q := Q) hθ
  have ht := FixedRankSign.sign _ hk h
  have he := regular_det (Q := Q) hf ((regular_iff (w * θ.e) M hm).mpr hd)
  change (w.toLinearMap.comp θ.e.toLinearMap).det = _ at he
  rw [LinearMap.det_comp] at he
  have hs : θ.e.toLinearMap.det * θ.e.toLinearMap.det = 1 := by
    have hu : IsUnit θ.e.toLinearMap.det := by
      rw [← LinearEquiv.coe_det]; exact θ.e.det.isUnit
    rcases Int.isUnit_iff.mp hu with hu | hu <;> simp [hu]
  have hw' : w.toLinearMap.det = (-1)^Module.finrank ℤ (LinearMap.ker (θ.e.toLinearMap - 1)) := by
    rw [← ht,show Module.finrank ℤ (Lattice Q) = Q.chart.rank by simp [RootOrientations.Lattice],← he,
      mul_left_comm,hs,mul_one]
  exact_mod_cast hw'

end Data
end Langlands.Stabilization.StandardModel.ChartWeyl
