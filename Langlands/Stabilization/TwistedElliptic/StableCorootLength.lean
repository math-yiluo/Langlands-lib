import Langlands.Stabilization.TwistedElliptic.RootOrbitWeyl

/-! # Determining an invariant coroot from the length of a reflected orbit sum -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist

set_option autoImplicit false

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} [Fintype ι] (d : Twist P)

/-- The orbit sum of coroots is perpendicular to the kernel of the
restricted root on invariant cocharacters. -/
theorem orthogonal_Nc (a : ι) (w : Y) (hw : d.θ' w = w)
    (ha : P.toLinearMap (P.root a) w = 0) : P.CorootForm w (d.Nc a) = 0 := by
  have fix (n : ℕ) : (d.θ' ^ n) w = w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hw]
  rw [Nc, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hz : P.toLinearMap (P.root ((d.σ ^ n) a)) w = 0 := by
    rw [d.root_pow, ← fix n, d.pairing_pow, ha]
  have h := pairing_mul_rootForm (P := P.flip) w ((d.σ ^ n) a)
  change P.toLinearMap (P.root _) w * _ = 2 * P.CorootForm w (P.coroot _) at h
  rw [hz, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by decide)

/-- Suppose the reflection with direction `y` and linear functional the
restricted root preserves the squared length of the orbit sum. Then `y`
is the orbit sum, doubled precisely when the self-pairing is one. -/
theorem coroot_of_length (a : ι) (y : Y) (hy : y ∈ P.corootSpan ℤ)
    (hf : d.θ' y = y) (ha : P.toLinearMap (P.root a) y = 2)
    (hl : P.CorootForm (d.Nc a - d.S a • y) (d.Nc a - d.S a • y) =
      P.CorootForm (d.Nc a) (d.Nc a)) :
    y = d.Nc a ∨ (d.S a = 1 ∧ y = d.Nc a + d.Nc a) := by
  let r := d.Nc a - d.S a • y
  have ho : P.CorootForm (r + d.Nc a) (d.Nc a) = 0 := by
    apply d.orthogonal_Nc
    · rw [map_add, map_sub, d.θ'_Nc, map_smul, hf]
    · rw [map_add, map_sub, map_smul, ha, smul_eq_mul, ← S]
      ring
  have hz : r + d.Nc a = 0 := by
    have hn : d.Nc a ∈ P.corootSpan ℤ := d.flip.N_mem a
    apply P.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero
    · exact add_mem (sub_mem hn (Submodule.smul_mem _ _ hy)) hn
    · have hs : P.CorootForm (d.Nc a) r = P.CorootForm r (d.Nc a) :=
        rootForm_comm (P := P.flip) _ _
      change P.CorootForm r r = _ at hl
      change P.CorootForm (r + d.Nc a) (r + d.Nc a) = 0
      simp only [map_add, LinearMap.add_apply] at ho ⊢
      linarith
  have he : d.S a • y = d.Nc a + d.Nc a := by
    dsimp [r] at hz
    exact sub_eq_zero.mp (by rw [show d.S a • y - (d.Nc a + d.Nc a) =
      -(d.Nc a - d.S a • y + d.Nc a) by abel, hz, neg_zero])
  rcases d.S_one_or_two a with h | h
  · exact Or.inr ⟨h, by rwa [h, one_smul] at he⟩
  · left
    rw [h, two_smul] at he
    apply (LinearMap.IsPerfPair.bijective_left P.flip.toLinearMap).injective
    ext x
    have e := congrArg (P.flip.toLinearMap.flip x) he
    rw [map_add, map_add] at e
    simp only [LinearMap.flip_apply] at e
    omega

end Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist
