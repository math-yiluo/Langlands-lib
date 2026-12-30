import Langlands.Stabilization.TwistedElliptic.RootOrbit
import Langlands.GroupScheme.Lie.RootOrbitRelativeWeights
import Langlands.GroupScheme.Absolute.AveragedCocharacterWeights
import Langlands.GroupScheme.Cartan.LieInduction
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Lie.SmoothDifferential
import Langlands.Endoscopy.Weighted.PrimeToFixedReduction

/-! # Fixed vectors on sums of root lines -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SignedRoot

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k]

section Linear

variable {V : Type*} [AddCommGroup V] [Module k V] (f : Module.End k V)
  {W : Submodule k V} (hf : ∀ x ∈ W, f x ∈ W)

include hf in
theorem pow_mem {x : V} (hx : x ∈ W) (n : ℕ) : (f ^ n) x ∈ W := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hf _ ih

include hf in
/-- On a line where a power of `f` has scalar different from one,
`f - 1` has image containing the line. -/
theorem mem_difference {x : V} (hx : x ∈ W) {n : ℕ} {s : k}
    (hs : s ≠ 1) (h : (f ^ n) x = s • x) : x ∈ W.map (f - 1) := by
  have ht (m : ℕ) : (f ^ m) x - x ∈ W.map (f - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hv : f ((f ^ m) x) - (f ^ m) x ∈ W.map (f - 1) :=
        ⟨_, pow_mem f hf hx m, rfl⟩
      rw [pow_succ', Module.End.mul_apply, ← sub_add_sub_cancel _ ((f ^ m) x) x]
      exact Submodule.add_mem _ hv ih
  have ht' := ht n
  rw [h, ← show (s - 1) • x = s • x - x by rw [sub_smul, one_smul]] at ht'
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hs)] using
    (W.map (f - 1)).smul_mem (s - 1)⁻¹ ht'

include hf in
/-- If a finite-dimensional invariant subspace has a nonzero fixed vector,
the difference map cannot cover it. -/
theorem not_le_difference [FiniteDimensional k V] {x : V}
    (hx : x ∈ W) (hx0 : x ≠ 0) (h : f x = x) : ¬ W ≤ W.map (f - 1) := by
  intro hle
  let g := (f - 1).restrict (p := W) (fun y hy => W.sub_mem (hf y hy) hy)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨z, hz, hzy⟩ := hle y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  have h0 : g ⟨x, hx⟩ = g 0 := by
    rw [map_zero]
    apply Subtype.ext
    change f x - x = 0
    rw [h, sub_self]
  exact hx0 (congrArg Subtype.val (LinearMap.injective_iff_surjective.mpr hg h0))

end Linear

variable {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Lie algebra weights of a connected fixed group, expressed inside
the ambient group. -/
theorem mem_roots_fixed [IsAffineHom H.X.hom]
    (j : H ⟶ G) [Mono j.hom.hom] (i : S.toGrp ⟶ H) (a : G ⟶ G)
    (hlie : (endomorphismFixedSubgroup a).lie k = LinearMap.range (Lie.targetMapLinear j k))
    (χ : characterLattice S) :
    χ ∈ roots i ↔ χ ≠ 0 ∧ ∃ x : Additive (lieKernel G k), x ≠ 0 ∧
      x ∈ weightSpace (i ≫ j) χ ∧ Lie.targetMapLinear a k x = x := by
  have hr (x : Additive (lieKernel G k)) : Lie.targetMapLinear a k x = x ↔
      x ∈ LinearMap.range (Lie.targetMapLinear j k) := by
    rw [← hlie, Endoscopy.Weighted.lie_endomorphismFixedSubgroup, LinearMap.mem_ker,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, eq_comm]
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
    refine ⟨h.1, _, ?_, lieKernelHomLinear_mem_weightSpace j i χ hy, (hr _).mpr ⟨y, rfl⟩⟩
    exact fun he => hy' (Lie.targetMapLinear_injective j _ (he.trans (map_zero _).symm))
  · rintro ⟨h, x, hx, hw, hf⟩
    obtain ⟨y, rfl⟩ := (hr _).mp hf
    have hy := (lieKernelHomLinear_mem_weightSpace_iff j i χ y).mp hw
    refine ⟨h, fun h0 => hx ?_⟩
    rw [h0, Submodule.mem_bot] at hy
    rw [hy, map_zero]

variable [LocallyOfFiniteType G.X.hom] {t : T.toGrp ⟶ G}
  {J : Type*} [Fintype J] {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
  (d : RootOrbit.Twist P) (f : Module.End k (Additive (lieKernel G k)))
  (hf : ∀ b, ∀ x ∈ weightSpace t (P.root b), f x ∈ weightSpace t (P.root (d.σ b)))

include hf in
omit [LocallyOfFiniteType G.X.hom] in
theorem pow_mem_root (b : J) {x : Additive (lieKernel G k)} (hx : x ∈ weightSpace t (P.root b))
    (n : ℕ) : (f ^ n) x ∈ weightSpace t (P.root ((d.σ ^ n) b)) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ' f, Module.End.mul_apply, pow_succ' d.σ, Equiv.Perm.mul_apply]
    exact hf _ _ ih

include hf in
/-- A vector whose first return is itself has a nonzero orbit sum. The
initial weight occurs exactly once before the return. -/
theorem orbit_sum_ne_zero (hT : IsSplitTorus T.toGrp) (b : J)
    {x : Additive (lieKernel G k)} (hx : x ∈ weightSpace t (P.root b)) (hne : x ≠ 0) :
    ∑ n ∈ Finset.range (d.per b), (f ^ n) x ≠ 0 := by
  classical
  let W := ⨆ (χ : characterLattice T) (_ : χ ≠ P.root b), weightSpace t χ
  have hdis : Disjoint (weightSpace t (P.root b)) W :=
    weightSpace_disjoint_iSup hT t (p := fun χ => χ ≠ P.root b) (not_not.mpr rfl)
  have hrest : (∑ n ∈ (Finset.range (d.per b)).erase 0, (f ^ n) x) ∈ W := by
    apply Submodule.sum_mem
    intro n hn
    obtain ⟨hn0, hnb⟩ := Finset.mem_erase.mp hn
    have hh := d.pow_ne_self (a := b) (Nat.pos_of_ne_zero hn0) (Finset.mem_range.mp hnb)
    have hne' : P.root ((d.σ ^ n) b) ≠ P.root b := fun he => hh (P.root.injective he)
    exact (le_iSup₂_of_le (P.root ((d.σ ^ n) b)) hne' le_rfl :
      weightSpace t (P.root ((d.σ ^ n) b)) ≤ W) (pow_mem_root d f hf b hx n)
  intro h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (d.per_pos b)), pow_zero,
    Module.End.one_apply, add_eq_zero_iff_eq_neg] at h
  exact hne (Submodule.disjoint_def.mp hdis _ hx (h.symm ▸ W.neg_mem hrest))

include hf in
/-- A restricted weight contains a nonzero fixed vector precisely when
at least one root over it has return scalar one. -/
theorem exists_fixed_iff (hT : IsSplitTorus T.toGrp) (hS : IsSplitTorus S.toGrp)
    (hP : IsRootDatumOf t P) (e : S ⟶ T) (χ : characterLattice S) (hχ : χ ≠ 0)
    (hstable : ∀ x ∈ weightSpace (CommGroupScheme.groupHom e ≫ t) χ,
      f x ∈ weightSpace (CommGroupScheme.groupHom e ≫ t) χ)
    (s : J → k) (hs : ∀ b, ∀ x ∈ weightSpace t (P.root b), (f ^ d.per b) x = s b • x) :
    (∃ x : Additive (lieKernel G k), x ≠ 0 ∧
      x ∈ weightSpace (CommGroupScheme.groupHom e ≫ t) χ ∧ f x = x) ↔
      ∃ b, s b = 1 ∧ e ≫ P.root b = χ := by
  let W := weightSpace (CommGroupScheme.groupHom e ≫ t) χ
  have hle (b : J) (hb : e ≫ P.root b = χ) : weightSpace t (P.root b) ≤ W := by
    apply le_trans _ (iSup_weightSpace_le_weightSpace_comp e t χ)
    exact le_iSup₂_of_le _ hb le_rfl
  constructor
  · rintro ⟨x, hx, hw, he⟩
    by_contra h
    apply not_le_difference f hstable hw hx he
    conv_lhs => rw [weightSpace_comp_eq_iSup_roots hT hS e t χ hχ]
    refine iSup_le fun ⟨⟨β, hβ⟩, hβχ⟩ => ?_
    rw [← hP.2.1] at hβ
    obtain ⟨b, rfl⟩ := hβ
    intro y hy
    exact mem_difference f hstable (hle b hβχ hy) (fun hs' => h ⟨b, hs', hβχ⟩) (hs b y hy)
  · rintro ⟨b, hb, he⟩
    have hroot : P.root b ∈ roots t := hP.2.1 ▸ Set.mem_range_self b
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hroot.2
    refine ⟨_, orbit_sum_ne_zero d f hf hT b hx hx0, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun n _ => pow_mem f hstable (hle b he hx) n
    · rw [map_sum]
      have hr : (f ^ d.per b) x = (f ^ 0) x := by rw [hs b x hx, hb]; simp
      simpa only [pow_succ', Module.End.mul_apply] using
        RootOrbit.sum_range_shift_one (fun n => (f ^ n) x) (d.per b) hr

end Langlands.Stabilization.TwistedElliptic.SignedRoot
