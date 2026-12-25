import Langlands.Stabilization.Spectral.SharpTorus

/-! # Central correction of the split lifts and noncentrality of the fixed torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open scoped Classical

namespace Langlands.Stabilization.Spectral

open Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.Nonstandard Local.DualTwist

universe w

namespace Sharp

private theorem power_sum {I : Type} (s : Finset I) (t : ℂˣ) (n : I → ℤ) :
    ∏ i ∈ s, t ^ n i = t ^ (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

private theorem two_power (n : ℤ) (h : (Units.mk0 (2 : ℂ) (by norm_num)) ^ n = 1) :
    n = 0 := by
  have hz := congrArg (fun t : ℂˣ => ‖(t : ℂ)‖) h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat,
    Units.val_one, norm_one] at hz
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp hz

/-- The diagonal one-parameter subgroup of the simple coroot torus
cannot land in the centre unless there are no simple roots. -/
private theorem empty_simple (B : BasedDatum.{0,0,0})
    (hc : ∀ t : ℂˣ, scProjection B (fun _ => t) ∈ dualCentre B) : IsEmpty B.simple := by
  let _ := Fintype.ofFinite B.I
  let _ := Fintype.ofFinite B.simple
  let v := ∑ i : B.simple, B.datum.root i
  have hv (j : B.I) : B.datum.coroot' j v = 0 := by
    let t := Units.mk0 (2 : ℂ) (by norm_num)
    have ht := hc t j
    change (∏ i : B.simple, t ^ (B.datum.coroot' j (B.datum.root i))) = 1 at ht
    rw [power_sum] at ht
    unfold v
    rw [map_sum]
    exact two_power _ ht
  have hz : v = 0 := by
    apply B.datum.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
    · exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i.val, rfl⟩
    · simp [RootPairing.rootForm_apply_apply, hv]
  constructor
  intro i
  have hi : LinearIndependent ℤ (fun j : B.simple => B.datum.root j) :=
    B.base.linearIndepOn_root.linearIndependent
  have h := Fintype.linearIndependent_iff.mp hi
    (fun _ => (1 : ℤ)) (by simpa only [one_smul, v] using hz) i
  exact one_ne_zero h

variable {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {N : EndoscopicDatum L a}

namespace SplitLift

variable (H : SplitLift N)

theorem fixed_mem {y : H.SC} (hy : H.aut y = y) : H.cover y ∈ N.dual := by
  change H.cover y ∈ {g | MonoidHom.inl (ComplexGL L.n) W g ∈ N.group}
  rw [N.dual_eq]
  have hp := H.connected.image H.cover H.continuous.continuousOn
  refine hp.subset_connectedComponentIn ⟨1, map_one _, map_one _⟩ ?_ ⟨y, hy, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨H.dual z, (H.lift z).trans (by rw [show H.aut z = z from hz])⟩

theorem section_in_dual (w : W) (h : H.parameter w = 1) :
    H.torus (H.z w).val * H.cover (H.x w) ∈ N.dual := by
  let u : U H.B H.twist :=
    ⟨project H.B H.twist (H.z w).val, _, (H.z w).property, rfl⟩
  have hrel : (u, H.defect w) ∈ (relation H.B H.twist).range :=
    (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨c, hc⟩ := hrel
  have hz : project H.B H.twist (scProjection H.B c.val) =
      project H.B H.twist (H.z w).val :=
    congrArg (fun p : U H.B H.twist × scCentre H.B => p.1.val) hc
  have hd : c.val / scAction H.B H.twist c.val = (H.defect w).val :=
    congrArg (fun p : U H.B H.twist × scCentre H.B => p.2.val) hc
  let t := (H.z w).val * (scProjection H.B c.val)⁻¹
  have ht : t * scProjection H.B c.val = (H.z w).val :=
    inv_mul_cancel_right (H.z w).val (scProjection H.B c.val)
  have hz' : t ∈ neutral H.B H.twist := by
    apply (QuotientGroup.eq_one_iff _).mp
    change project H.B H.twist t = 1
    have hp := congrArg (project H.B H.twist) ht
    rw [map_mul, hz] at hp
    exact mul_right_cancel (hp.trans (one_mul _).symm)
  have hx : H.aut (H.scTorus c.val * H.x w) = H.scTorus c.val * H.x w := by
    rw [map_mul, H.pinned, H.equation, ← mul_assoc, ← map_mul, ← hd, mul_div_cancel]
  have hm := N.dual.mul_mem (H.neutral_mem _ hz') (H.fixed_mem hx)
  rw [map_mul H.cover, H.project_torus, ← mul_assoc, ← map_mul H.torus, ht] at hm
  exact hm

theorem matrix_mem (h : ∀ w, H.parameter w = 1) (g : ComplexGL L.n × W) (hg : g ∈ N.group) :
    g.1 ∈ N.dual := by
  obtain ⟨b, w⟩ := g
  let y := H.torus (H.z w).val * H.cover (H.x w)
  have hm : b * y⁻¹ ∈ N.dual := by
    have hp := N.group.mul_mem hg (N.group.inv_mem (H.section_mem w))
    change (b * y⁻¹, w * w⁻¹) ∈ N.group at hp
    rw [mul_inv_cancel] at hp
    exact hp
  exact (mul_mem_cancel_right (N.dual.inv_mem (show y ∈ N.dual from
    H.section_in_dual w (h w)))).mp hm

end SplitLift

private theorem dual_central (he : N.IsElliptic)
    (hm : ∀ g ∈ N.group, g.1 ∈ N.dual)
    (ht : ∀ s ∈ N.dual, ∀ t ∈ N.dual, s * t = t * s) :
    N.dual ≤ center L.toMatrixLGroup := by
  have hp : IsPreconnected (N.dual : Set (ComplexGL L.n)) := by
    change IsPreconnected {g | MonoidHom.inl (ComplexGL L.n) W g ∈ N.group}
    rw [N.dual_eq]
    exact isPreconnected_connectedComponentIn
  intro s hs
  apply he
  refine hp.subset_connectedComponentIn N.dual.one_mem ?_ hs
  intro t ht'
  refine ⟨ht', ?_⟩
  intro x hx
  exact Prod.ext (ht _ ht' _ (hm x hx)) (by change (1 : W) * x.2 = x.2 * 1; simp)

end Sharp

theorem sharpTorus : SharpTorusStatement.{w} := by
  intro W _ _ L a N H h
  refine ⟨H.matrix_mem h, ?_⟩
  intro he ht
  have hc := Sharp.dual_central he (H.matrix_mem h) ht
  apply Sharp.empty_simple
  intro t
  apply H.reflects
  rw [← H.project_torus]
  apply hc
  apply H.fixed_mem
  rw [H.pinned]
  rfl

end Langlands.Stabilization.Spectral
