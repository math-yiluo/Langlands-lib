import Langlands.Stabilization.TwistedElliptic.RootOrbit
import Langlands.LinearAlgebra.RootDatumCoweightFace

/-! # Integral differences in a based coroot lattice -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit

open Module LinearAlgebra.RootDatumCoweightFace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

private theorem basis_difference {M I : Type*} [AddCommGroup M] (b : Basis I ℤ M)
    (t : M →ₗ[ℤ] M) (ht : ∀ i, ∃ j, t (b i) = b j) {n : ℕ} (hn : 0 < n) (x : M)
    (hx : ∑ k ∈ Finset.range n, (t ^ k) x = 0) : ∃ y, y - t y = x := by
  classical
  let S := LinearMap.range (LinearMap.id - t)
  let Q := M ⧸ S
  let q : M →ₗ[ℤ] Q := S.mkQ
  let f : M →ₗ[ℤ] (Q →₀ ℤ) := b.constr ℤ (fun i => Finsupp.single (q (b i)) 1)
  have hq (a : M) : q a = q (t a) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨a, rfl⟩
  have hf : f.comp t = f := by
    apply b.ext
    intro i
    obtain ⟨j, hj⟩ := ht i
    rw [LinearMap.comp_apply, hj]
    simp only [f, Basis.constr_basis]
    rw [← hj, ← hq]
  have hpow (k : ℕ) : f ((t ^ k) x) = f x := by
    induction k with
    | zero => rw [pow_zero, Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ← LinearMap.comp_apply, hf, ih]
  have hzero : (n : ℤ) • f x = 0 := by
    have hz := congrArg f hx
    rw [map_sum, map_zero] at hz
    simpa only [hpow, Finset.sum_const, Finset.card_range, natCast_zsmul] using hz
  have hfx := (smul_eq_zero_iff_right (Int.ofNat_ne_zero.mpr hn.ne')).mp hzero
  let l := Finsupp.linearCombination ℤ (id : Q → Q)
  have hl : l.comp f = q := by
    apply b.ext
    intro i
    simp [l, f]
  have hxq : q x = 0 := by rw [← hl, LinearMap.comp_apply, hfx, map_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp hxq

/-- A zero orbit sum in a lattice spanned by a permuted independent family
is an integral difference in the same lattice. -/
theorem span_difference {M I : Type*} [AddCommGroup M] (b : I → M) (hb : LinearIndependent ℤ b)
    (t : M ≃ₗ[ℤ] M) (ht : ∀ i, ∃ j, t (b i) = b j) {n : ℕ} (hn : 0 < n) (x : M)
    (hx : x ∈ Submodule.span ℤ (Set.range b)) (hz : ∑ k ∈ Finset.range n, (t ^ k) x = 0) :
    ∃ y ∈ Submodule.span ℤ (Set.range b), y - t y = x := by
  let S := Submodule.span ℤ (Set.range b)
  have hs : S ≤ S.comap t.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := ht i
    exact Submodule.subset_span ⟨j, hj.symm⟩
  let u : S →ₗ[ℤ] S := t.toLinearMap.restrict (fun _ h => hs h)
  have hu (i : I) : ∃ j, u (Basis.span hb i) = Basis.span hb j := by
    obtain ⟨j,hj⟩ := ht i
    refine ⟨j, Subtype.ext ?_⟩
    change t ((Basis.span hb i).val) = (Basis.span hb j).val
    simpa only [Basis.coe_span_apply] using hj
  let x' : S := ⟨x,hx⟩
  have hpow (k : ℕ) : S.subtype ((u ^ k) x') = (t ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ← ih]
      rfl
  have hx' : ∑ k ∈ Finset.range n, (u ^ k) x' = 0 := by
    apply S.subtype_injective
    simp only [map_sum, hpow, hz, map_zero]
  obtain ⟨y, hy⟩ := basis_difference (Basis.span hb) u hu hn x' hx'
  exact ⟨y.val, y.property, congrArg Subtype.val hy⟩

variable {J X Y : Type*} [Fintype J] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} [P.IsReduced] (d : Twist P)

/-- The base of indecomposable roots positive on the regular cocharacter of the twist. -/
def Twist.signBase : P.Base := (exists_base_support P d.ν d.ν_ne).choose

/-- The regular sign condition makes the simple coroots a permuted family. -/
theorem Twist.signBase_stable (i : J) (hi : i ∈ d.signBase.support) :
    d.σ i ∈ d.signBase.support := by
  have hb : (d.signBase.support : Set J) = _ := (exists_base_support P d.ν d.ν_ne).choose_spec
  change i ∈ (d.signBase.support : Set J) at hi
  change d.σ i ∈ (d.signBase.support : Set J)
  rw [hb] at hi ⊢
  refine ⟨(d.ν_σ i).mpr hi.1, ?_⟩
  intro j hj k hk he
  obtain ⟨j, rfl⟩ := d.σ.surjective j
  obtain ⟨k, rfl⟩ := d.σ.surjective k
  rw [d.root_σ, d.root_σ, d.root_σ, ← map_add] at he
  rcases hi.2 j ((d.ν_σ j).mp hj) k ((d.ν_σ k).mp hk) (d.θ.injective he) with h | h
  · left; rw [d.root_σ, h, map_zero]
  · right; rw [d.root_σ, h, map_zero]

/-- Integral exactness for the norm kernel on the coroot lattice. -/
theorem Twist.coroot_difference {n : ℕ} (hn : 0 < n) (x : Y) (hx : x ∈ P.corootSpan ℤ)
    (hz : ∑ k ∈ Finset.range n, (d.θ' ^ k) x = 0) : ∃ y ∈ P.corootSpan ℤ, y - d.θ' y = x := by
  let b := d.signBase
  have he : P.corootSpan ℤ = Submodule.span ℤ (Set.range fun i : b.support => P.coroot i) := by
    have hi : Set.range (fun i : b.support => P.coroot i) = P.coroot '' (b.support : Set J) := by
      ext a
      exact ⟨fun ⟨i, h⟩ => ⟨i.val, i.property, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    rw [hi, b.span_int_coroot_support]
  rw [he] at hx ⊢
  apply span_difference _ b.linearIndepOn_coroot d.θ' _ hn x hx hz
  intro i
  exact ⟨⟨_, d.signBase_stable i i.property⟩, (d.coroot_σ i).symm⟩

end Langlands.Stabilization.TwistedElliptic.RootOrbit
