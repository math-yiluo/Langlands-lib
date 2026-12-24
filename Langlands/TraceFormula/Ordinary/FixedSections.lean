import Langlands.TraceFormula.Ordinary.InducingSections
import Mathlib.Topology.LocallyConstant.Basic

/-! # Fixed vectors detected in the compact picture -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped InnerProductSpace Classical

namespace Langlands.TraceFormula.Ordinary.InducingSections

open TwistedDiscrete

universe v w

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]
  {i : M →* H} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)
  {U K : Type} [Group U] [Group K] (j : U →* M) (l : K →* H)

/-- The sum of a finite orbit is invariant. -/
theorem orbit_sum (s : R.sections) (hf : (Set.range fun k => R.ρ (l k) s.val).Finite) (k : K) :
    R.ρ (l k) (∑ y ∈ hf.toFinset, y) = ∑ y ∈ hf.toFinset, y := by
  rw [map_sum]
  refine Finset.sum_bij (fun y _ => R.ρ (l k) y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp hy
    refine hf.mem_toFinset.mpr ⟨k * g, ?_⟩
    change R.ρ (l (k * g)) s.val = _
    rw [map_mul l, map_mul R.ρ]
    rfl
  · exact fun _ _ _ _ he => (R.isometry (l k)).injective he
  · intro y hy
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp hy
    refine ⟨_, hf.mem_toFinset.mpr ⟨k⁻¹ * g, rfl⟩, ?_⟩
    change (R.ρ (l k) * R.ρ (l (k⁻¹ * g))) s.val = _
    rw [← map_mul R.ρ, ← map_mul l, mul_inv_cancel_left]

/-- A Hilbert fixed vector pairs nontrivially with some fixed section. -/
theorem fixed_section (hf : ∀ s : R.sections, (Set.range fun k => R.ρ (l k) s.val).Finite)
    (v : R.E) (hv : v ≠ 0) (hk : ∀ k, R.ρ (l k) v = v) :
    ∃ s : R.sections, ⟪v, s.val⟫_ℂ ≠ 0 ∧ ∀ k, R.ρ (l k) s.val = s.val := by
  have hs : ∃ s : R.sections, ⟪v, s.val⟫_ℂ ≠ 0 := by
    by_contra! h
    have he : Set.EqOn (fun x => ⟪v, x⟫_ℂ) (fun _ => (0 : ℂ)) (R.sections : Set R.E) :=
      fun x hx => h ⟨x, hx⟩
    exact hv (inner_self_eq_zero.mp (he.closure (continuous_const.inner continuous_id)
      continuous_const (R.dense v)))
  obtain ⟨s, hs⟩ := hs
  have hmem : ∑ y ∈ (hf s).toFinset, y ∈ R.sections := by
    apply R.sections.sum_mem
    intro y hy
    obtain ⟨k, rfl⟩ := (hf s).mem_toFinset.mp hy
    exact R.stable _ _
  refine ⟨⟨_, hmem⟩, ?_, R.orbit_sum l s (hf s)⟩
  have hc : ((hf s).toFinset.card : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact Finset.card_ne_zero.mpr ⟨_, (hf s).mem_toFinset.mpr ⟨1, rfl⟩⟩
  change ⟪v, ∑ y ∈ (hf s).toFinset, y⟫_ℂ ≠ 0
  rw [inner_sum, Finset.sum_congr rfl (g := fun _ => ⟪v, s.val⟫_ℂ) ?_,
    Finset.sum_const, nsmul_eq_mul]
  · exact mul_ne_zero hc hs
  · intro y hy
    obtain ⟨k, rfl⟩ := (hf s).mem_toFinset.mp hy
    nth_rw 1 [← hk k]
    exact (R.isometry _).inner_map_map _ _

variable [TopologicalSpace K]

/-- Smoothness at the compact level and determination by evaluations at
points where the smaller compact group acts by right translations. -/
def CompactPicture : Prop :=
  (∀ s : R.sections, IsLocallyConstant fun k => R.ρ (l k) s.val) ∧
  ∀ s : R.sections, (∀ x, (∀ u, ∃ k, i (j u) * x = x * l k) → R.eval s x = 0) → s = 0

/-- A sufficient factorization, as in the Iwasawa decomposition away from
the test places. The second factor need only normalize the compact image. -/
theorem compactPicture_of_factorization (P : Subgroup H)
    (hs : ∀ s : R.sections, IsLocallyConstant fun k => R.ρ (l k) s.val)
    (hu : ∀ u, i (j u) ∈ l.range)
    (hd : ∀ g : H, ∃ p : P, ∃ x ∈ Subgroup.normalizer l.range, g = p.val * x)
    (ha : ∀ p : P, ∃ a : π.model.P.space →ₗ[ℂ] π.model.P.space,
      ∀ s x, R.eval s (p.val * x) = a (R.eval s x)) : R.CompactPicture j l := by
  refine ⟨hs, fun s h => R.injective ?_⟩
  rw [map_zero]
  funext g
  obtain ⟨p, x, hx, rfl⟩ := hd g
  obtain ⟨a, ha⟩ := ha p
  have he : R.eval s x = 0 := by
    apply h x
    intro u
    obtain ⟨k, hk⟩ := (Subgroup.mem_normalizer_iff''.mp hx _).mp (hu u)
    exact ⟨k, by rw [hk, mul_assoc, mul_inv_cancel_left]⟩
  rw [ha, he, map_zero]
  rfl

/-- Transfer of a fixed vector through the compact picture of an induction. -/
theorem inducing_fixed [CompactSpace K] (hp : R.CompactPicture j l)
    (v : R.E) (hv : v ≠ 0) (hk : ∀ k, R.ρ (l k) v = v) :
    ∃ y : π.model.P.space, y ≠ 0 ∧ ∀ u, π.model.act (j u) y = y := by
  obtain ⟨s, hs, hfix⟩ := R.fixed_section l (fun s => (hp.1 s).range_finite) v hv hk
  by_contra hn
  have he : s = 0 := by
    apply hp.2
    intro x hx
    by_contra hne
    apply hn
    refine ⟨R.eval s x, hne, fun u => ?_⟩
    obtain ⟨k, h⟩ := hx u
    rw [← R.covariance, h, ← R.translate, show (⟨R.ρ (l k) s.val, R.stable (l k) s⟩ : R.sections) = s
      from Subtype.ext (hfix k)]
  exact hs (by rw [he]; exact inner_zero_right _)

end Langlands.TraceFormula.Ordinary.InducingSections
