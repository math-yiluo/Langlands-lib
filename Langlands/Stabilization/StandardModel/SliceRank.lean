import Langlands.Stabilization.StandardModel.ChartSigns

/-! # The fixed character lattice on a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient WeylCoordinates CommutingPair CentralQuotientReduction SigmaRecursion
open WeylDisplacement (point covers)
open RootParity (Points chi)
open RootOrientations (Lattice)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}
  (B : BasedTorus A) (Q : BasedTorus G) (hl : B.T ≤ Q.T)

theorem change_pow (F : Change Q.chart Q.chart s) {k : ℕ} (hp : s ^ k = 1) :
    F.lattice ^ k = 1 := by
  have h (i : ℕ) (a z) : torusCharacter ((F.lattice ^ i) a) (F.points^[i] z) =
      torusCharacter a z ∧ point Q (F.points^[i] z) = s^i * point Q z * (s^i)⁻¹ := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [Function.iterate_succ_apply',pow_succ',LinearEquiv.mul_apply,F.pairing]
      refine ⟨hi.1,?_⟩
      rw [show ∀ y, point Q (F.points y) = s * point Q y * s⁻¹ from F.conjugate,
        hi.2,pow_succ']; group
  apply LinearEquiv.ext
  intro a
  apply character_inj
  intro z
  have ht := h k a z
  have hz : F.points^[k] z = z := WeylDisplacement.injective Q (by simpa [hp] using ht.2)
  rw [hz] at ht
  exact ht.1

theorem change_order (F : Change Q.chart Q.chart s) (hf : IsOfFinOrder s) :
    IsOfFinOrder F.lattice := by
  obtain ⟨k,hk,hp⟩ := hf.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,change_pow Q F hp⟩

theorem pull_span {f} (hf : f ∈ functions Q.chart.rank) :
    (fun z => f (embedding B Q hl z)) ∈ Submodule.span ℂ
      (Set.range (fun a => torusCharacter (restriction B Q hl a))) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact Submodule.subset_span ⟨a,funext (restrict_eval B Q hl a)⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ _ hx

theorem restriction_onto : Function.Surjective (restriction B Q hl) := by
  have h (i : Fin B.chart.rank) : ∃ a, restriction B Q hl a = Pi.single i 1 := by
    let b : Lattice B := Pi.single i 1
    obtain ⟨p,hp⟩ := B.chart.inverse_regular i
    have hmem := pull_span B Q hl (eval_mem p _ (entries Q.chart))
    have he : (fun z => MvPolynomial.eval (matrixCoords (Q.chart.coord (embedding B Q hl z)).val) p)
        = torusCharacter b := by
      funext z
      change MvPolynomial.eval (matrixCoords (point Q (embedding B Q hl z))) p = _
      rw [embed_point]
      specialize hp (B.chart.coord z)
      simp only [MulEquiv.symm_apply_apply] at hp
      refine hp.trans ?_
      unfold torusCharacter
      rw [Finset.prod_eq_single i]
      · simp [b]
      · intro j _ hj
        simp [b,hj]
      · simp
    rw [he] at hmem
    by_contra hn
    have hne : chi b ∉ Set.range (fun a => chi (restriction B Q hl a)) := by
      rintro ⟨a,ha⟩
      exact hn ⟨a,character_inj fun z => DFunLike.congr_fun ha z⟩
    apply (linearIndependent_monoidHom (Points B.chart.rank) ℂ).notMem_span_image hne
    rw [← Set.range_comp]
    exact hmem
  choose v hv using h
  intro a
  refine ⟨∑ i, a i • v i,?_⟩
  simp only [map_sum,map_smul,hv]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem fixed_inj (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hB : B.T = P.T)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (F : Change Q.chart Q.chart s)
    {a b : Lattice Q} (ha : F.lattice a = a) (hb : F.lattice b = b)
    (he : restriction B Q hl a = restriction B Q hl b) : a = b := by
  apply character_inj
  intro z
  obtain ⟨x,hx,_,⟨t,rfl⟩,ht⟩ := decompose P Q hr hs hf (hB.ge.trans hl) hn (Q.chart.coord z).property
  obtain ⟨y,hy⟩ := covers B (hB.ge hx)
  obtain ⟨u,hu⟩ := covers Q t.property
  have hz : z = F.points.symm u * u⁻¹ * embedding B Q hl y := by
    apply WeylDisplacement.injective Q
    have e : point Q (F.points.symm u) = s⁻¹ * point Q u * s⁻¹⁻¹ := F.symm.conjugate u
    rw [map_mul,map_mul,map_inv,embed_point,e,inv_inv,hu,hy]
    exact ht.symm
  have h (c) (hc : F.lattice c = c) : torusCharacter c z = torusCharacter (restriction B Q hl c) y := by
    have hv : chi c (F.points.symm u) = chi c u := by
      have hh := F.pairing c (F.points.symm u)
      rw [hc,MulEquiv.apply_symm_apply] at hh
      exact hh.symm
    rw [restrict_eval,hz]
    change chi c _ = chi c _
    rw [map_mul,map_mul,map_inv,hv,mul_inv_cancel₀ (RootParity.ne c u),one_mul]
  rw [h a ha,h b hb,he]

variable (P : BasedTorus (cent G s)) (hB : B.T = P.T)
  (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (F : Change Q.chart Q.chart s)

include hB in
theorem norm_lift (hf : IsOfFinOrder s) :
    ∃ k : ℕ, 0 < k ∧ ∃ v : Lattice B →ₗ[ℤ] Lattice Q,
      ∀ a, F.lattice (v a) = v a ∧ restriction B Q hl (v a) = k • a := by
  let r := restriction B Q hl
  obtain ⟨k,hk,hp⟩ := ChartWeyl.finite_power (Q := Q) (change_order Q F hf)
  obtain ⟨u,hu⟩ := r.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (restriction_onto B Q hl))
  let f := F.lattice.toLinearMap
  have hc : B.T ≤ Subgroup.centralizer {s} := fun _ hx =>
    (neutral_le_self _ (P.le (hB.le hx))).2
  refine ⟨k,hk,(∑ i ∈ Finset.range k, f^i).comp u,fun a => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.sum_apply]
  let g (i : ℕ) := (f^i) (u a)
  constructor
  · rw [map_sum]
    have he (i : ℕ) : F.lattice ((f ^ i) (u a)) = g (i+1) := by
      unfold g
      rw [pow_succ']; rfl
    simp_rw [he]
    apply add_right_cancel (b := g 0)
    rw [← Finset.sum_range_succ' g,Finset.sum_range_succ,show g k = g 0 by simp [g,f,hp]]
  · have he (i : ℕ) : restriction B Q hl ((f^i) (u a)) = a := by
      induction i with
      | zero =>
        rw [pow_zero,Module.End.one_apply]
        exact LinearMap.congr_fun hu a
      | succ i hi =>
        rw [pow_succ',Module.End.mul_apply]
        exact (restrict_fixed B Q hl hc F _).trans hi
    simp only [map_sum,he,Finset.sum_const,Finset.card_range]

include hB hn hl in
theorem fixed_rank (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s) :
    Module.finrank ℤ (LinearMap.ker (F.lattice.toLinearMap - 1)) = B.chart.rank := by
  let W := LinearMap.ker (F.lattice.toLinearMap - 1)
  have h (a) : a ∈ W ↔ F.lattice a = a := sub_eq_zero
  have hb : Module.finrank ℤ (Lattice B) = B.chart.rank := by simp [RootOrientations.Lattice]
  rw [← hb]
  apply le_antisymm
  · apply LinearMap.finrank_le_finrank_of_injective (f := (restriction B Q hl).comp W.subtype)
    exact fun a b he => Subtype.ext (fixed_inj B Q hl hr hs hf P hB hn F
      ((h _).mp a.property) ((h _).mp b.property) he)
  · obtain ⟨k,hk,v,hv⟩ := norm_lift B Q hl P hB F hf
    apply LinearMap.finrank_le_finrank_of_injective
      (f := v.codRestrict W (fun a => (h _).mpr (hv a).1))
    intro a b he
    have he' : v a = v b := congrArg Subtype.val he
    apply nsmul_right_injective hk.ne'
    exact (hv a).2.symm.trans ((congrArg (restriction B Q hl) he').trans (hv b).2)

end Langlands.Stabilization.StandardModel.RegularSlice
