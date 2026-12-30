import Langlands.Stabilization.TwistedElliptic.SignedRootDescent
import Langlands.Stabilization.TwistedElliptic.SignedRootWeights
import Langlands.GroupScheme.Reductive.InvariantFormRoots
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # The sign on the root line of a divisible restricted root -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Stabilization.TwistedElliptic.SignedRoot

open GroupScheme GroupScheme.SplitKillingForm

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type u} [Field k]

section Linear

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- To check a scalar action on a line it suffices to test one nonzero vector. -/
theorem scalar_on_line {U : Submodule k V} (hU : Module.finrank k U = 1)
    {f : Module.End k V} {c : k} {x : V} (hx : x ∈ U) (hx0 : x ≠ 0) (he : f x = c • x) :
    ∀ y ∈ U, f y = c • y := by
  intro y hy
  have hne : (⟨x, hx⟩ : U) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hU hne ⟨y, hy⟩
  have hay : a • x = y := congrArg Subtype.val ha
  rw [← hay, map_smul, he, smul_comm]

theorem pow_injective {f : Module.End k V} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ⇑(f ^ n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => rw [pow_succ']; exact hf.comp ih

end Linear

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
  {J : Type u} [Fintype J] {P : RootDatum J (characterLattice S) (cocharacterLattice S)}
  (hG : IsConnectedReductive G) (hS : IsSplitTorus S.toGrp) (hi : IsMaximalTorus i)
  (hP : IsRootDatumOf i P) (d : RootOrbit.Twist P) (θ : G ≅ G)

local notation "V" => Additive (lieKernel G k)
local notation "f" => Lie.targetMapLinear θ.hom k

private theorem pow_lie (n : ℕ) (x y : V) : (f ^ n) ⁅x, y⁆ = ⁅(f ^ n) x, (f ^ n) y⁆ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', Module.End.mul_apply, ih, Lie.targetMapLinear_lie]

variable [CharZero k]

include hG hS hi hP in
/-- An adjacent pair in an orbit gives a nonzero bracket. The difference
of the two roots does not occur, so Jacobi reduces nonvanishing to their
Cartan integer. -/
theorem adjacent_pair (a : J) (ha : d.S a = 1) :
    ∃ x ∈ weightSpace i (P.root a), x ≠ 0 ∧
      ∀ y ∈ weightSpace i (P.root ((d.σ ^ (d.per a / 2)) a)), y ≠ 0 → ⁅x, y⁆ ≠ 0 := by
  have := hG.smooth
  let m := d.per a / 2
  let b := (d.σ ^ m) a
  have hpair : P.pairing b a = -1 := d.pairing_half_symm a ha
  have hne : P.root b ≠ P.root a := by
    intro he
    have hba : b = a := P.root.injective he
    rw [hba, RootPairing.pairing_same] at hpair
    norm_num at hpair
  have hz : weightSpace i (-P.root a + P.root b) = ⊥ := by
    by_contra h0
    rcases InvariantFormRoots.eq_zero_or_mem_range hP _ h0 with h | ⟨c, hc⟩
    · rw [add_comm, ← sub_eq_add_neg, sub_eq_zero] at h
      exact hne h
    · apply d.root_ne_sub a m 0 c
      rw [hc, add_comm, sub_eq_add_neg, pow_zero, Equiv.Perm.one_apply]
  obtain ⟨x, hx, z, hzm, hxz⟩ := exists_rootPair hG hS i hi P hP a
  refine ⟨x, hx, ?_, ?_⟩
  · intro h0
    apply InvariantFormRoots.corootVector_coroot_ne_zero hG hS i hi P hP a
    rw [← hxz, h0, zero_lie]
  · intro y hy hy0 hxy
    have hzy := Lie.lie_mem_weightSpace_add i hzm hy
    rw [hz, Submodule.mem_bot] at hzy
    have hbr : ⁅⁅x, z⁆, y⁆ = 0 := by rw [lie_lie, hzy, hxy, lie_zero, lie_zero, sub_zero]
    rw [hxz, Lie.lie_cocharacterLieVector_of_mem_torusWeight i _ _ hy,
      latticePairing_root_coroot hP, hpair] at hbr
    exact hy0 (by simpa using hbr)

include hG hS hi hP in
/-- The half-return interchanges the two factors of the bracket, hence
acts by minus one on the line of their sum and on each translate. -/
theorem long_return (hf : ∀ a, ∀ x ∈ weightSpace i (P.root a), f x ∈ weightSpace i (P.root (d.σ a)))
    (hshort : ∀ a, ¬ d.long a → ∀ x ∈ weightSpace i (P.root a), (f ^ d.per a) x = x)
    {b : J} (hb : d.long b) : ∀ x ∈ weightSpace i (P.root b), (f ^ d.per b) x = (-1 : k) • x := by
  have := hG.smooth
  obtain ⟨a, ha, n, rfl⟩ := hb
  let m := d.per a / 2
  have hper : d.per a = m + m := (d.S_one_structure a ha).1.trans (two_mul m)
  have hj : Function.Injective f := Lie.targetMapLinear_injective θ.hom k
  obtain ⟨x, hx, hx0, hxy⟩ := adjacent_pair hG hS hi hP d a ha
  let y := (f ^ m) x
  have hy := pow_mem_root d f hf a hx m
  have hy0 : y ≠ 0 := fun h => hx0 (pow_injective hj m (h.trans (map_zero _).symm))
  have hz0 : ⁅x, y⁆ ≠ 0 := hxy y hy hy0
  have hz : ⁅x, y⁆ ∈ weightSpace i (P.root (d.c a)) := by
    rw [d.root_c a ha]
    exact Lie.lie_mem_weightSpace_add i hx hy
  have hret : (f ^ m) y = x := by
    unfold y
    rw [← Module.End.mul_apply, ← pow_add, ← hper, hshort a (d.not_long_of_S ha) x hx]
  have hswap : (f ^ m) ⁅x, y⁆ = -⁅x, y⁆ := by
    rw [pow_lie, hret]
    exact (lie_skew y x).symm
  have hh := pow_mem_root d f hf (d.c a) hz n
  have hh0 : (f ^ n) ⁅x, y⁆ ≠ 0 := fun h => hz0 (pow_injective hj n (h.trans (map_zero _).symm))
  refine scalar_on_line (finrank_weightSpace_root hG hS i hi P hP _) hh hh0 ?_
  rw [d.per_pow, d.per_c _ ha, ← Module.End.mul_apply, ← pow_add, Nat.add_comm, pow_add,
    Module.End.mul_apply, hswap, map_neg, neg_one_smul]

end Langlands.Stabilization.TwistedElliptic.SignedRoot
