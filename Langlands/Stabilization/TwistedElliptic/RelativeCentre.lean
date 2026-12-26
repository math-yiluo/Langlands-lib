import Langlands.Stabilization.TwistedElliptic.CentralLift
import Langlands.GroupScheme.Torus.FiniteCharacterSeparation
import Langlands.Endoscopy.LocalDuality.TorusRestrictionProof
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The integral map dual to the central difference -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RelativeCentre

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open Multiplicative Representation GroupScheme.FiniteCharacterSeparation

universe u

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D)

/-- Every Galois operator on the centre module occurs on a lift in the
endoscopic group. -/
theorem lift_action (σ : Gal(AlgebraicClosure F/F)) :
    ∃ b ∈ D.group, A.G.ρ (A.projection b.2) = A.G.ρ σ := by
  have ho := A.G.smooth.preimage (show Continuous (fun τ => σ⁻¹ * τ) from
    continuous_const.mul continuous_id)
  obtain ⟨w, hw⟩ := A.dense.exists_mem_open ho ⟨σ, by
    change σ⁻¹ * σ ∈ A.G.ρ.ker
    rw [inv_mul_cancel]
    exact A.G.ρ.ker.one_mem⟩
  obtain ⟨s, _, hs⟩ := D.split
  exact ⟨s w, (hs w).1, by rw [(hs w).2]; exact (MonoidHom.eq_iff A.G.ρ).mpr hw⟩

/-- On central matrices conjugation by `s` induces the character action `pull`. -/
theorem twist_eval (z : center L.toMatrixLGroup) :
    ∃ y : center L.toMatrixLGroup, y.val = D.s * z.val * D.s⁻¹ ∧
      ∀ m, A.G.eval y (ofAdd m) = A.G.eval z (ofAdd (A.pull m)) := by
  obtain ⟨y, hy, he⟩ := A.twist z
  refine ⟨y, ?_, he⟩
  have h := Subgroup.mem_centralizer_iff.mp y.property.2 _ D.s_mem
  calc
    _ = (D.s * L.twist⁻¹) * y.val * (D.s * L.twist⁻¹)⁻¹ := by
      rw [h, mul_inv_cancel_right]
    _ = _ := by rw [hy]; group

private theorem separate {x y : A.G.M}
    (h : ∀ z, A.G.eval z (ofAdd x) = A.G.eval z (ofAdd y)) : x = y := by
  by_contra hn
  let : AddGroup.FG A.G.M := Module.Finite.iff_addGroup_fg.mp A.G.fg
  obtain ⟨n, hn, hne⟩ := exists_not_mem_multiples (sub_ne_zero.mpr hn)
  let Q := A.G.M ⧸ multiples n
  let : Finite Q := finite_quotient hn.ne'
  let q : A.G.M →+ Q := QuotientAddGroup.mk' (multiples n)
  have he : ofAdd (q x) = ofAdd (q y) := by
    apply (CommGroup.forall_apply_eq_apply_iff (Multiplicative Q) (M := ℂ)).mp
    intro ψ
    obtain ⟨z, hz⟩ := A.G.eval.surjective (ψ.comp q.toMultiplicative)
    have ht := h z
    rw [hz] at ht
    exact ht
  apply hne
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q (x - y) = 0
  rw [map_sub, ofAdd.injective he, sub_self]

/-- The central cocycle in the endoscopic conjugacy relation acts trivially
by conjugation on the centre. Hence `pull` commutes with the Galois action. -/
theorem pull_action (σ : Gal(AlgebraicClosure F/F)) (m : A.G.M) :
    A.pull (A.G.ρ σ m) = A.G.ρ σ (A.pull m) := by
  obtain ⟨b, hb, hσ⟩ := lift_action A σ
  rw [← hσ]
  apply separate A
  intro y
  obtain ⟨z, hz, _⟩ := A.G.action _ (L.group.inv_mem (D.le hb)) y
  obtain ⟨y', hy', he⟩ := A.G.action b (D.le hb) z
  have ey : y' = y := Subtype.ext (by
    rw [hy', hz, Prod.fst_inv]
    group)
  subst y'
  obtain ⟨s, hs, es⟩ := twist_eval A z
  obtain ⟨t, ht, et⟩ := twist_eval A y
  obtain ⟨u, hu, eu⟩ := A.G.action b (D.le hb) s
  have ec : D.s * b.1 * D.s⁻¹ = D.cocycle b.2 * b.1 := congrArg Prod.fst (D.conj b hb)
  have hcomm := Subgroup.mem_centralizer_iff.mp u.property.2 _ (D.isCocycle.2.1 b.2).1
  have htu : t = u := by
    apply Subtype.ext
    calc
      _ = (D.s * b.1 * D.s⁻¹) * s.val * (D.s * b.1 * D.s⁻¹)⁻¹ := by
        rw [ht, hy', hs]
        group
      _ = D.cocycle b.2 * u.val * (D.cocycle b.2)⁻¹ := by rw [ec, hu]; group
      _ = _ := by rw [hcomm, mul_inv_cancel_right]
  rw [← et, htu, eu, es, he]

/-- The characters of the ambient centre trivial on its intersection
with the endoscopic dual. -/
def characters : Submodule ℤ A.G.M :=
  ⨅ z : center L.toMatrixLGroup, ⨅ _ : z.val ∈ D.dual,
    (MonoidHom.toAdditiveRight (A.G.eval z)).toIntLinearMap.ker

theorem mem_characters (m : A.G.M) :
    m ∈ characters A ↔ ∀ z : center L.toMatrixLGroup, z.val ∈ D.dual →
      A.G.eval z (ofAdd m) = 1 := by
  simp only [characters, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

/-- The annihilator is stable under Galois. -/
def relative : Subrepresentation A.G.ρ where
  toSubmodule := characters A
  apply_mem_toSubmodule σ m hm := by
    obtain ⟨b, hb, hσ⟩ := lift_action A σ
    rw [← hσ]
    apply (mem_characters A _).mpr
    intro z hz
    obtain ⟨y, hy, he⟩ := A.G.action _ (L.group.inv_mem (D.le hb)) z
    have hy' : y.val ∈ D.dual := by
      rw [hy, Prod.fst_inv, inv_inv]
      have h := D.group.mul_mem (D.group.mul_mem (D.group.inv_mem hb)
        (show (z.val, (1 : W)) ∈ D.group from hz)) hb
      change (b.1⁻¹ * z.val * b.1, (1 : W)) ∈ D.group
      simpa only [mul_one, inv_mul_cancel] using
        (show (b.1⁻¹ * z.val * b.1, b.2⁻¹ * 1 * b.2) ∈ D.group from h)
    have h := he (A.G.ρ (A.projection b.2) m)
    rw [Prod.snd_inv, map_inv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at h
    exact h.symm.trans ((mem_characters A m).mp hm y hy')

theorem difference_mem (m : A.G.M) : A.pull m - m ∈ characters A := by
  apply (mem_characters A _).mpr
  intro z hz
  obtain ⟨y, hy, he⟩ := twist_eval A z
  have ey : y = z := Subtype.ext (by rw [hy, D.commute_s_of_mem_dual hz, mul_inv_cancel_right])
  rw [ofAdd_sub, map_div, ← he, ey, div_self']

/-- The integral character map dual to `z ↦ s z s⁻¹ z⁻¹`. -/
def difference : IntertwiningMap A.G.ρ (relative A).toRepresentation where
  toLinearMap := (A.pull.toLinearMap - 1).codRestrict (characters A) (difference_mem A)
  isIntertwining' σ := by
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    change A.pull (A.G.ρ σ m) - A.G.ρ σ m = A.G.ρ σ (A.pull m - m)
    rw [pull_action, map_sub]

theorem difference_val (m : A.G.M) : (difference A m).val = A.pull m - m := rfl

end Langlands.Stabilization.TwistedElliptic.RelativeCentre
