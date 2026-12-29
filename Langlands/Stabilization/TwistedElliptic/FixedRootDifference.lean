import Langlands.Stabilization.TwistedElliptic.PairTateCoroot

/-! # The kernel of restriction on the root lattice -/

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {J X Y : Type*} [Fintype J] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} (d : Twist P)

/-- Pairing trivially with every orbit sum of coroots forces the norm of
an element of the root lattice to vanish. -/
theorem root_norm_eq_zero (x : X) (hx : x ∈ P.rootSpan ℤ)
    (hnc : ∀ i, P.toLinearMap x (d.Nc i) = 0) :
    ∑ k ∈ Finset.range (orderOf d.σ), (d.θ ^ k) x = 0 := by
  let n := orderOf d.σ
  let z := ∑ k ∈ Finset.range n, (d.θ ^ k) x
  have hz : z ∈ P.rootSpan ℤ := by
    refine Submodule.sum_mem _ fun k _ => ?_
    have hle : P.rootSpan ℤ ≤ (P.rootSpan ℤ).comap (d.θ ^ k).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(d.σ ^ k) i, d.root_pow k i⟩
    exact hle hx
  have hθ : d.θ z = z := by
    have hn : (d.θ ^ n) x = x := by
      have hle : P.rootSpan ℤ ≤ LinearMap.ker ((d.θ ^ n).toLinearMap - LinearMap.id) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change (d.θ ^ n) (P.root i) - P.root i = 0
        rw [← d.root_pow, show d.σ ^ n = 1 from pow_orderOf_eq_one _, Equiv.Perm.one_apply,
          sub_self]
      exact sub_eq_zero.mp (hle hx)
    unfold z
    rw [map_sum]
    simp_rw [← LinearEquiv.mul_apply, ← pow_succ']
    exact sum_range_shift_one (fun k => (d.θ ^ k) x) n hn
  have hpair (i : J) : P.toLinearMap z (P.coroot i) = 0 := by
    have he : P.toLinearMap z (d.Nc i) = 0 := by
      unfold z
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← d.θ'_pow_Nc i k, d.pairing_pow, hnc]
    unfold Nc at he
    rw [map_sum] at he
    simp only [d.pairing_fixed' _ _ hθ, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.ofNat_ne_zero.mpr (d.per_pos i).ne')
  apply P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hz
  rw [RootPairing.rootForm_apply_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact mul_eq_zero_of_left (hpair i) _

/-- The annihilator of the orbit sums of coroots in the root lattice
consists of integral differences for the twist. -/
theorem root_difference [P.IsReduced] (x : X) (hx : x ∈ P.rootSpan ℤ)
    (hnc : ∀ i, P.toLinearMap x (d.Nc i) = 0) :
    ∃ y ∈ P.rootSpan ℤ, y - d.θ y = x := by
  let b := d.signBase
  have he : P.rootSpan ℤ = Submodule.span ℤ (Set.range fun i : b.support => P.root i) := by
    have hi : Set.range (fun i : b.support => P.root i) = P.root '' (b.support : Set J) := by
      ext a
      exact ⟨fun ⟨i, h⟩ => ⟨i.val, i.property, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    rw [hi, b.span_int_root_support]
  have hz := d.root_norm_eq_zero x hx hnc
  rw [he] at hx ⊢
  apply span_difference _ b.linearIndepOn_root d.θ _ (orderOf_pos d.σ) x hx hz
  intro i
  exact ⟨⟨_, d.signBase_stable i i.property⟩, (d.root_σ i).symm⟩

end Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist
