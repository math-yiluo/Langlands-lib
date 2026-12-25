import Langlands.Stabilization.StandardModel.FibreComparison

/-! # Factoring out the common values and comparing the expansions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open FibreComparison

universe u v

private theorem singleFibre : Single := by
  intro n G S σ D R a b A B ha hb
  let := D.finite
  have h₁ : spectral D a = iWeight D * A := by
    unfold spectral iWeight weylWeight
    rw [Rat.cast_mul, Rat.cast_sum, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc,
      Finset.sum_mul]
    refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro w hw
    rw [ha w (Finset.mem_filter.mp hw).2]
  have h₂ : endoscopic σ G R b = eWeight σ G R * B := by
    unfold endoscopic eWeight
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hb s hs]
  exact ⟨h₁, h₂, fun h => by rw [h₁, h₂, h, mul_sub]⟩

private theorem commuteWeight (z : ℂ) (a : ℝ) (b : ℂ) : z * (a * b) = a * z * b := by
  rw [← mul_assoc, mul_comm z]

theorem fibreComparison : FibreComparisonStatement.{u,v} := by
  refine ⟨singleFibre, ?_⟩
  intro hσ hs ha h W _ L P _ ψ F _ _ H _ D σ p X A c T hT hd
  have hw (x : ψ.Components) : i X h x = e X h x := (hσ h ψ X.barred x).1
  have hsingle (x : ψ.Components) (f : D.symmetric σ) :=
    singleFibre h.constants (T.weyl x) (T.reps x) (fun w => T.op x w f)
      (fun s => T.endo x s f) (X.op hs x f) (X.endo hs (ψ.s * x) f)
      (fun w hw => hd.1 x w hw f) (fun s hs' => hd.2 x s hs' f)
  have hop (f) : A.invariant f - A.zeroR f = (c : ℂ) *
      ∑ x : (X.terms hs ha).S, (i X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) * X.op hs x f := by
    rw [hT.spectral_eq]
    refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro x _
    have he : iWeight (T.weyl x) = i X h x :=
      ((hσ h ψ X.barred x).2.1 (T.weyl x)).trans (hw x).symm
    rw [(hsingle x f).1, he]
    exact commuteWeight _ _ _
  have hendo (f) : A.invariant f - A.zeroS f = (c : ℂ) *
      ∑ x : (X.terms hs ha).S, (e X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) *
        X.endo hs ((X.terms hs ha).sPsi * x) f := by
    rw [hT.endoscopic_eq]
    refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro x _
    have he : eWeight h.constants X.barred.group (T.reps x) = e X h x :=
      ((hσ h ψ X.barred x).2.2 _ (T.elliptic x)).trans (hw x)
    rw [(hsingle x f).2.1, he]
    exact commuteWeight _ _ _
  have diff (f) : A.zeroS f - A.zeroR f = (c : ℂ) *
      ∑ x : (X.terms hs ha).S, (i X h x : ℂ) * (((X.terms hs ha).sign x : ℤ) : ℂ) *
        (X.op hs x f - X.endo hs ((X.terms hs ha).sPsi * x) f) := by
    rw [← sub_sub_sub_cancel_left (A.zeroR f) (A.zeroS f) (A.invariant f), hop, hendo,
      ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (_ * ·) (Finset.sum_congr rfl ?_)
    intro x _
    rw [hw x, mul_sub]
  refine ⟨hop, hendo, hw, diff, ?_⟩
  intro hglob
  funext f
  symm
  apply sub_eq_zero.mp
  rw [diff, Finset.sum_eq_zero, mul_zero]
  intro x _
  rw [hglob x]
  exact mul_eq_zero_of_right _ (sub_self _)

end Langlands.Stabilization.StandardModel
