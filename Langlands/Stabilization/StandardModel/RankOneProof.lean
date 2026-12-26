import Langlands.Stabilization.StandardModel.RankOneRoots
import Langlands.Stabilization.StandardModel.WeylWeightsProof

/-! # The signed Weyl average in the exceptional rank-one families -/

noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient
open scoped Classical

universe u v

namespace RankOneBlock

variable {n : ℕ} {G : Subgroup (ComplexGL n)} (M : RankOneBlock G) {s g : ComplexGL n}

private def signAction (w : Bool) : Matrix (Fin 1) (Fin 1) ℤ := if w then -1 else 1

private theorem acts (hc : ∀ x, s * M.cover x = M.cover x * s) (w : Bool) (α : Fin 1 → ℤ)
    (z z' : Fin 1 → ℂˣ)
    (he : M.normalizerRep s w * (M.torusEquiv z').val = (M.torusEquiv z).val * M.normalizerRep s w) :
    torusCharacter ((signAction w).mulVec α) z = torusCharacter α z' := by
  have comm (y : Fin 1 → ℂˣ) : s * (M.torusEquiv y).val = (M.torusEquiv y).val * s :=
    M.torus_induction (p := fun t => s * t = t * s) (M.torusEquiv y).property fun t => hc (diag t)
  cases w
  · change s * (M.torusEquiv z').val = (M.torusEquiv z).val * s at he
    rw [comm, mul_right_cancel_iff] at he
    obtain rfl := M.torusEquiv.injective (Subtype.ext he)
    simp [signAction]
  · change s * M.cover reflection * (M.torusEquiv z').val =
      (M.torusEquiv z).val * (s * M.cover reflection) at he
    rw [mul_assoc, M.reflect_inv (M.torusEquiv z').property, ← mul_assoc, ← mul_assoc,
      ← comm, mul_right_cancel_iff, mul_left_cancel_iff] at he
    have hz : z'⁻¹ = z := M.torusEquiv.injective (by rw [map_inv]; exact Subtype.ext he)
    subst z
    simp [signAction, Matrix.neg_mulVec, torusCharacter]

/-- The entire fibre, with the identity indexed by `false` and the reflection by `true`. -/
def fibre (hs : s ∈ Component G g) (hc : ∀ x, s * M.cover x = M.cover x * s) :
    WeylFibre G (Component G g) where
  base := M.base
  W := Bool
  rep := M.normalizerRep s
  mem := M.normalizerRep_mem hs hc
  complete := M.normalizerRep_complete hs hc
  action := signAction
  induced := M.acts hc

private theorem regular (w : Bool) : (signAction w - 1).det ≠ 0 ↔ w = true := by
  rw [Matrix.det_fin_one, Matrix.sub_apply]
  cases w <;> norm_num [signAction]

private theorem regular_data (a : ℤ) (w : Bool) (hw : (signAction w - 1).det ≠ 0) :
    rootSign {fun _ => a} (signAction w) = -1 ∧ (signAction w - 1).det.natAbs = 2 := by
  obtain rfl := (regular w).mp hw
  rw [Matrix.det_fin_one, Matrix.sub_apply]
  norm_num [signAction, rootSign, Matrix.neg_mulVec, Finset.filter_singleton]

/-- The signed Weyl average of the explicit fibre is `-1/4`. -/
theorem value (hs : s ∈ Component G g) (hc : ∀ x, s * M.cover x = M.cover x * s) :
    iWeight (M.fibre hs hc) = -1 / 4 := by
  change (rankOneWeight (3 - M.e) : ℝ) = -1 / 4
  rw [rankOneWeight_eq]; norm_num

end RankOneBlock

open RankOneBlock

/-- Arthur §4.5 and Mok §5.7: the rank-one Weyl fibre over each component, and the
coefficients `-1/4` with full elliptic set on a barred parameter centralizer. -/
theorem rankOne : RankOneStatement.{u,v} := by
  constructor
  · intro n G M g hg
    obtain ⟨s, hs, hc⟩ := M.signs g hg
    refine ⟨M.fibre hs hc, rfl, Finset.card_singleton _, ?_, ?_, regular_data (3 - M.e),
      rfl, M.value hs hc⟩
    · change Nat.card Bool = 2
      simp
    · exact ⟨true, (regular true).mpr rfl, fun w => (regular w).mp⟩
  · intro h W _ P _ L ψ B M
    have comparison (x : B.Components) (D : WeylFibre B.group (B.component x)) :
        iWeight D = B.ePsi h.1 h.constants x :=
      h.constants_spec.2.2.1 B.group B.reductive (Quotient.out x).val (Quotient.out x).property
        D _ (B.ellReps_spec h.1 x)
    have he (x : B.Components) : B.ePsi h.1 h.constants x = -1 / 4 := by
      obtain ⟨s,hs,hc⟩ := M.signs (Quotient.out x).val (Quotient.out x).property
      exact (comparison x (M.fibre hs hc)).symm.trans (M.value hs hc)
    constructor
    · apply Set.eq_univ_of_forall
      intro y
      let x := ψ.barredEquiv B y
      have hn : (B.ellReps h.1 x).Nonempty := by
        by_contra h₀
        have hz := he x
        change eWeight h.constants B.group (B.ellReps h.1 x) = -1 / 4 at hz
        unfold eWeight at hz
        rw [Finset.not_nonempty_iff_eq_empty.mp h₀, Finset.sum_empty] at hz
        norm_num at hz
      obtain ⟨r, hr⟩ := hn
      exact ⟨r, (B.ellReps_spec h.1 x).1 r hr⟩
    · intro x
      refine ⟨?_, he x⟩
      have hi : (B.iPsi h.1 x : ℝ) = -1 / 4 := (comparison x (B.weyl h.1 x)).trans (he x)
      exact_mod_cast hi

end Langlands.Stabilization.StandardModel
