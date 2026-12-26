import Langlands.Stabilization.StandardModel.FixedTorus
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A norm calculation for translation in a torus coset -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

namespace FixedTorus

variable {n : ℕ} {T : Subgroup (ComplexGL n)} (A : TorusChart T) {s : ComplexGL n}

private theorem continuousCoord : Continuous (fun z => (A.coord z).val) := by
  have h : Continuous fun z => (A.coord z).val.val := by
    apply continuous_matrix
    intro i j
    obtain ⟨p, hp⟩ := A.regular i j
    have hc : Continuous fun z : Fin A.rank → ℂˣ => fun u : Bool × Fin A.rank =>
        ((if u.1 then z u.2 else (z u.2)⁻¹) : ℂˣ).val := by
      apply continuous_pi
      rintro ⟨b, k⟩
      cases b
      · exact Units.continuous_coe_inv.comp (continuous_apply k)
      · exact Units.continuous_val.comp (continuous_apply k)
    exact ((MvPolynomial.continuous_eval p).comp hc).congr hp
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv, Subgroup.coe_inv] using h.comp continuous_inv

include A in
private theorem comm {x y : ComplexGL n} (hx : x ∈ T) (hy : y ∈ T) : x * y = y * x := by
  have hh : (⟨x,hx⟩ : T) * ⟨y,hy⟩ = ⟨y,hy⟩ * ⟨x,hx⟩ := by
    apply A.coord.symm.injective
    rw [map_mul, map_mul, mul_comm]
  exact congrArg Subtype.val hh

private theorem root {m : ℕ} (hm : 0 < m) (z : Fin A.rank → ℂˣ) :
    ∃ w : Fin A.rank → ℂˣ, w ^ m = z := by
  have he (i : Fin A.rank) : ∃ t : ℂˣ, t ^ m = z i := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (z i).val hm
    have hn : t ≠ 0 := by rintro rfl; exact (z i).ne_zero (ht.symm.trans (zero_pow hm.ne'))
    exact ⟨Units.mk0 t hn, Units.ext ((Units.val_pow_eq_pow_val _ m).trans ht)⟩
  choose w hw using he
  exact ⟨w, funext fun i => by rw [Pi.pow_apply, hw]⟩

private def orbitProduct (s x : ComplexGL n) : ℕ → ComplexGL n
  | 0 => 1
  | j + 1 => x * MulAut.conj s (orbitProduct s x j)

variable (hs : s ∈ Subgroup.normalizer (T : Set _))

include hs in
private theorem conj_mem {x : ComplexGL n} (hx : x ∈ T) : MulAut.conj s x ∈ T :=
  (Subgroup.mem_normalizer_iff.mp hs x).mp hx

include A hs in
private theorem telescope {x : ComplexGL n} (hx : x ∈ T) (j : ℕ) :
    orbitProduct s x j ∈ T ∧ ∃ u ∈ T, u * orbitProduct s x j = x ^ j * MulAut.conj s u := by
  induction j with
  | zero => exact ⟨T.one_mem, 1, T.one_mem, by simp [orbitProduct]⟩
  | succ j ih =>
    obtain ⟨hn, u, hu, he⟩ := ih
    refine ⟨T.mul_mem hx (conj_mem hs hn), x ^ j * MulAut.conj s u,
      T.mul_mem (T.pow_mem hx _) (conj_mem hs hu), ?_⟩
    rw [orbitProduct, mul_assoc, ← mul_assoc (MulAut.conj s u), comm A (conj_mem hs hu) hx,
      mul_assoc x, ← map_mul, he, pow_succ, mul_assoc]

private theorem cyclic (s x : ComplexGL n) (j : ℕ) :
    orbitProduct s x j * MulAut.conj (s ^ j) x = x * MulAut.conj s (orbitProduct s x j) := by
  induction j with
  | zero => simp [orbitProduct]
  | succ j ih =>
    rw [orbitProduct, pow_succ', map_mul, MulAut.mul_apply, mul_assoc, ← map_mul, ih]

private theorem productCont (s : ComplexGL n) (j : ℕ) :
    Continuous (fun z => orbitProduct s (A.coord z).val j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [orbitProduct, MulAut.conj_apply]
    exact (continuousCoord A).mul ((continuous_const.mul ih).mul continuous_const)

include hs in
private theorem fixed {m : ℕ} (hc : ∀ t ∈ T, s ^ m * t = t * s ^ m) (z : Fin A.rank → ℂˣ) :
    orbitProduct s (A.coord z).val m ∈ fixedTorus T s := by
  let H := T ⊓ Subgroup.centralizer {s}
  have hmem (w : Fin A.rank → ℂˣ) : orbitProduct s (A.coord w).val m ∈ H := by
    let x := (A.coord w).val
    have hx : x ∈ T := (A.coord w).property
    have hn := (telescope A hs hx m).1
    have hcy := cyclic s x m
    have hfix : MulAut.conj (s ^ m) x = x := by
      rw [MulAut.conj_apply, hc x hx, mul_inv_cancel_right]
    rw [hfix, comm A hn hx] at hcy
    have he := (mul_left_cancel hcy).symm
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
    exact ⟨hn, Subgroup.mem_centralizer_singleton_iff.mpr he.symm⟩
  let f : (Fin A.rank → ℂˣ) → H := fun w => ⟨_, hmem w⟩
  have hf : Continuous f := (productCont A s m).subtype_mk _
  have ho (j : ℕ) : orbitProduct s 1 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [orbitProduct, ih]
  have hone : f 1 = 1 := Subtype.ext (by simp [f, ho])
  have hz : z ∈ connectedComponent (1 : Fin A.rank → ℂˣ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _
  have h := hf.mapsTo_connectedComponent 1 hz
  rw [hone] at h
  exact ⟨f z, h, rfl⟩

end FixedTorus

open FixedTorus

/-- Every point `t * s` of the coset is conjugate under the torus to a translate of `s` by the
connected fixed torus. With `a` conjugation by `s` and `x ∈ T` an `m`-th root of `t`, the
translate is by the norm `x * a x * ⋯ * a ^ (m - 1) x`. -/
theorem fixedTorus_translation : FixedTorusStatement := by
  rintro n T A s hs ⟨m, hm, hc⟩ t ht
  obtain ⟨z, hz⟩ := root A hm (A.coord.symm ⟨t,ht⟩)
  have ht' : (A.coord z).val ^ m = t := by
    rw [← Subgroup.coe_pow, ← map_pow, hz, MulEquiv.apply_symm_apply]
  obtain ⟨u, hu, he⟩ := (telescope A hs (A.coord z).property m).2
  refine ⟨u, hu, _, fixed A hs hc z, ?_⟩
  rw [ht', MulAut.conj_apply] at he
  rw [← mul_assoc, he]
  group

end Langlands.Stabilization.StandardModel
