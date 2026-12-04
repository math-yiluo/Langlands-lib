import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.SignInvariance
import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Thom

/-! # Extension of the root sections to the closure of the base set -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial

section General

lemma MapClusterPt.prod_of_tendsto {α β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    {f : Filter α} {u : α → β} {v : α → γ} {a : β} {b : γ} (hu : MapClusterPt a f u)
    (hv : Tendsto v f (𝓝 b)) : MapClusterPt (a, b) f (fun x => (u x, v x)) := by
  rw [mapClusterPt_iff_frequently] at hu ⊢
  intro s hs
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hs
  exact ((hu U hU).and_eventually (hv hV)).mono fun x ⟨h1, h2⟩ => hUV ⟨h1, h2⟩

lemma mem_of_mapClusterPt_of_eventually {α β : Type*} [TopologicalSpace β] {f : Filter α}
    {u : α → β} {a : β} {C : Set β} (hC : IsClosed C) (ha : MapClusterPt a f u)
    (hu : ∀ᶠ x in f, u x ∈ C) : a ∈ C := by
  by_contra h
  have := mapClusterPt_iff_frequently.1 ha Cᶜ (hC.isOpen_compl.mem_nhds h)
  obtain ⟨x, h1, h2⟩ := (this.and_eventually hu).exists
  exact h1 h2

lemma zero_mem_uIcc_of_mul_neg {u w : ℝ} (h : u * w < 0) : (0 : ℝ) ∈ Set.uIcc u w := by
  rcases mul_neg_iff.1 h with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · exact Set.mem_uIcc.2 (Or.inr ⟨hw.le, hu.le⟩)
  · exact Set.mem_uIcc.2 (Or.inl ⟨hu.le, hw.le⟩)

/-- A real polynomial with a simple root `t` changes sign at `t`. -/
lemma eventually_sign_change {g : ℝ[X]} {t : ℝ} (hg : g.eval t = 0)
    (hg' : (derivative g).eval t ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), g.eval (t - δ) * g.eval (t + δ) < 0 := by
  obtain ⟨h, hgh⟩ : ∃ h, (X - C t) * h = g := ⟨_, mul_divByMonic_eq_iff_isRoot.2 hg⟩
  have hht : h.eval t ≠ 0 := by
    rw [← hgh, derivative_mul] at hg'
    simpa using hg'
  have hlim : Tendsto (fun δ : ℝ => h.eval (t - δ) * h.eval (t + δ)) (𝓝 0)
      (𝓝 (h.eval t * h.eval t)) := by
    have : Continuous fun δ : ℝ => h.eval (t - δ) * h.eval (t + δ) :=
      (h.continuous.comp (continuous_const.sub continuous_id)).mul
        (h.continuous.comp (continuous_const.add continuous_id))
    simpa using this.tendsto 0
  have hpos : 0 < h.eval t * h.eval t := mul_self_pos.2 hht
  filter_upwards [(hlim.eventually (eventually_gt_nhds hpos)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ hδ hδ0
  have hδ0' : 0 < δ := hδ0
  rw [← hgh]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  have : (t - δ - t) * h.eval (t - δ) * ((t + δ - t) * h.eval (t + δ)) =
      -(δ * δ) * (h.eval (t - δ) * h.eval (t + δ)) := by ring
  rw [this]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hδ0' hδ0')) hδ

end General

variable {n : ℕ}

/-- The roots of the specializations of a polynomial with constant nonzero leading coefficient
are bounded, locally uniformly in the base point (Cauchy's bound). -/
lemma eventually_roots_bounded {F : (MvPolynomial (Fin n) ℝ)[X]} (hF : LcConst F)
    (x0 : Fin n → ℝ) : ∃ M, ∀ᶠ x in 𝓝 x0, ∀ t, (spec x F).eval t = 0 → |t| ≤ M := by
  obtain ⟨c, hc, hFc⟩ := hF
  set B : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i ∈ Finset.range F.natDegree, |MvPolynomial.eval x (F.coeff i)|) / |c| + 1
  have hB : ∀ x t, (spec x F).eval t = 0 → |t| ≤ B x := by
    intro x t ht
    have hne : spec x F ≠ 0 := LcConst.spec_ne_zero ⟨c, hc, hFc⟩ x
    have h1 := IsRoot.norm_lt_cauchyBound hne ht
    have h2 : cauchyBound (spec x F) ≤
        (∑ i ∈ Finset.range F.natDegree, ‖MvPolynomial.eval x (F.coeff i)‖₊) / ‖c‖₊ + 1 := by
      rw [cauchyBound, LcConst.natDegree_spec ⟨c, hc, hFc⟩ x, leadingCoeff_spec hFc hc x]
      gcongr
      refine Finset.sup_le fun i hi => ?_
      rw [Polynomial.coeff_map]
      exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval x (F.coeff i)‖₊)
        (fun _ _ => by positivity) hi
    have h3 : (‖t‖₊ : ℝ) < (∑ i ∈ Finset.range F.natDegree,
        ‖MvPolynomial.eval x (F.coeff i)‖₊ : NNReal) / ‖c‖₊ + 1 :=
      NNReal.coe_lt_coe.2 (h1.trans_le h2)
    simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_sum] at h3
    exact h3.le
  have hBc : Continuous B := by
    refine Continuous.add (Continuous.div_const ?_ _) continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_abs.comp (MvPolynomial.continuous_eval _)
  refine ⟨B x0 + 1, ?_⟩
  filter_upwards [(hBc.tendsto x0).eventually (eventually_lt_nhds (lt_add_one (B x0)))]
    with x hx t ht
  exact (hB x t ht).trans hx.le

/-- The product of the members of `Q`, as a polynomial in `X 0` over the base variables. -/
abbrev prodFib (Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)) : (MvPolynomial (Fin n) ℝ)[X] :=
  ∏ q ∈ Q, MvPolynomial.finSuccEquiv ℝ n q

lemma eval_spec_prodFib_eq_zero_iff {Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    {x : Fin n → ℝ} {t : ℝ} :
    (spec x (prodFib Q)).eval t = 0 ↔ ∃ q ∈ Q, (fib x q).eval t = 0 := by
  rw [spec, prodFib, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff]

lemma dvd_prodFib {Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)} {q : MvPolynomial (Fin (n + 1)) ℝ}
    (hq : q ∈ Q) : MvPolynomial.finSuccEquiv ℝ n q ∣ prodFib Q :=
  Finset.dvd_prod_of_mem _ hq

/-- Iterated derivatives of a member of a family closed under `∂/∂X 0` are zero or members. -/
lemma iterate_pderiv_mem {Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    (hQd : ∀ q ∈ Q, MvPolynomial.pderiv 0 q ≠ 0 → MvPolynomial.pderiv 0 q ∈ Q)
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : q ∈ Q) (k : ℕ) :
    (⇑(MvPolynomial.pderiv 0))^[k] q = 0 ∨ (⇑(MvPolynomial.pderiv 0))^[k] q ∈ Q := by
  induction k with
  | zero => exact Or.inr hq
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · left
      rw [h, map_zero]
    · by_cases h0 : MvPolynomial.pderiv 0 ((⇑(MvPolynomial.pderiv 0))^[k] q) = 0
      · exact Or.inl h0
      · exact Or.inr (hQd _ h h0)

variable {Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
  (hQ : ∀ q ∈ Q, LcConst (MvPolynomial.finSuccEquiv ℝ n q))
  (hQd : ∀ q ∈ Q, MvPolynomial.pderiv 0 q ≠ 0 → MvPolynomial.pderiv 0 q ∈ Q)
  {Z : Set (Fin n → ℝ)} {l : ℕ} {ξ : Fin l → (Fin n → ℝ) → ℝ}
  (hroots : ∀ x ∈ Z, ∀ t : ℝ, (spec x (prodFib Q)).eval t = 0 ↔ ∃ j, ξ j x = t)
  (hsign : ∀ q ∈ Q, ∀ j, ∀ x ∈ Z, ∀ y ∈ Z,
    SignType.sign ((fib x q).eval (ξ j x)) = SignType.sign ((fib y q).eval (ξ j y)))

include hQ hQd hroots hsign in
/-- Each root section has a limit at every point of the closure of the base set: its cluster
points satisfy the relaxed sign conditions of the derivatives of a member of `Q` vanishing on
its graph, so by Thom's lemma there is only one, and the sections are locally bounded. -/
lemma exists_tendsto (j : Fin l) {x0 : Fin n → ℝ} (hx0 : x0 ∈ closure Z) :
    ∃ a, Tendsto (ξ j) (𝓝[Z] x0) (𝓝 a) := by
  have : (𝓝[Z] x0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx0
  obtain ⟨z, hz⟩ : Z.Nonempty := nonempty_of_mem (self_mem_nhdsWithin (s := Z) (a := x0))
  obtain ⟨q, hq, hqz⟩ := eval_spec_prodFib_eq_zero_iff.1 ((hroots z hz _).2 ⟨j, rfl⟩)
  let σ : ℕ → SignType := fun k => SignType.sign ((derivative^[k] (fib z q)).eval (ξ j z))
  have hσ0 : σ 0 = 0 := by simp [σ, hqz]
  have hσ : ∀ k, ∀ x ∈ Z, SignType.sign ((derivative^[k] (fib x q)).eval (ξ j x)) = σ k := by
    intro k x hx
    simp only [σ]
    rw [← fib_iterate_pderiv, ← fib_iterate_pderiv]
    rcases iterate_pderiv_mem hQd hq k with h | h
    · rw [h]
      simp only [fib, spec, map_zero, Polynomial.map_zero, eval_zero]
    · exact hsign _ h j x hx z hz
  obtain ⟨M, hM⟩ := eventually_roots_bounded (lcConst_prod _ _ hQ) x0
  have hmem : ∀ᶠ x in 𝓝[Z] x0, ξ j x ∈ Set.Icc (-M) M := by
    filter_upwards [nhdsWithin_le_nhds hM, self_mem_nhdsWithin] with x hx hxZ
    exact abs_le.1 (hx _ ((hroots x hxZ _).2 ⟨j, rfl⟩))
  obtain ⟨a0, -, ha0⟩ :=
    isCompact_Icc.exists_mapClusterPt (f := 𝓝[Z] x0) (u := ξ j) (le_principal_iff.2 hmem)
  have hthom : ∀ a, MapClusterPt a (𝓝[Z] x0) (ξ j) → a ∈ thomSet (fib x0 q) σ := by
    intro a ha k
    have hpair := MapClusterPt.prod_of_tendsto (v := id) ha
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hc : Continuous fun p : ℝ × (Fin n → ℝ) => (derivative^[k] (fib p.2 q)).eval p.1 := by
      simpa only [fib_iterate_pderiv] using
        continuous_eval_fib ((⇑(MvPolynomial.pderiv 0))^[k] q)
    have hC := (isClosed_relSign (σ k)).preimage hc
    have hev : ∀ᶠ x in 𝓝[Z] x0, (ξ j x, id x) ∈
        (fun p : ℝ × (Fin n → ℝ) => (derivative^[k] (fib p.2 q)).eval p.1) ⁻¹'
          {v | RelSign (σ k) v} := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact relSign_of_sign_eq (hσ k x hx)
    have hmemC := mem_of_mapClusterPt_of_eventually hC hpair hev
    exact hmemC
  have hf : fib x0 q ≠ 0 := (hQ q hq).spec_ne_zero x0
  exact ⟨a0, isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hmem fun a _ ha =>
    thomSet_subsingleton hf hσ0 (hthom a ha) (hthom a0 ha0)⟩

include hQ hQd hroots hsign in
/-- At every point of the closure of the base set, the roots of the members of `Q` are exactly
the values of the extended root sections. -/
lemma roots_closure {x0 : Fin n → ℝ} (hx0 : x0 ∈ closure Z) (t : ℝ) :
    (∃ q ∈ Q, (fib x0 q).eval t = 0) ↔ ∃ j, extendFrom Z (ξ j) x0 = t := by
  have : (𝓝[Z] x0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx0
  have hlim : ∀ j, Tendsto (ξ j) (𝓝[Z] x0) (𝓝 (extendFrom Z (ξ j) x0)) := fun j =>
    tendsto_extendFrom (exists_tendsto hQ hQd hroots hsign j hx0)
  constructor
  · rintro ⟨q, hq, hqt⟩
    have hf : fib x0 q ≠ 0 := (hQ q hq).spec_ne_zero x0
    set m := rootMultiplicity t (fib x0 q) with hm_def
    have hm : 0 < m := (rootMultiplicity_pos hf).2 hqt
    have h1 := (lt_rootMultiplicity_iff_isRoot_iterate_derivative hf).1
      (show m - 1 < m by omega)
    have h2 : ¬ (derivative^[m] (fib x0 q)).IsRoot t := fun h =>
      lt_irrefl m ((lt_rootMultiplicity_iff_isRoot_iterate_derivative hf).2 fun m' hm' => by
        rcases hm'.lt_or_eq with h' | rfl
        · exact h1 m' (by omega)
        · exact h)
    set p := (⇑(MvPolynomial.pderiv 0))^[m - 1] q with hp_def
    have hgt : (fib x0 p).eval t = 0 := by
      rw [hp_def, fib_iterate_pderiv]
      exact h1 (m - 1) le_rfl
    have hg't : (derivative (fib x0 p)).eval t ≠ 0 := by
      rw [hp_def, fib_iterate_pderiv, ← Function.iterate_succ_apply' derivative,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      exact h2
    have hpQ : p ∈ Q := by
      rcases iterate_pderiv_mem hQd hq (m - 1) with h | h
      · exfalso
        apply hg't
        rw [hp_def, h]
        simp only [fib, spec, map_zero, Polynomial.map_zero, eval_zero]
      · exact h
    by_contra hne
    push Not at hne
    have hδ2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < |extendFrom Z (ξ j) x0 - t| := by
      refine (eventually_all.2 fun j => ?_).filter_mono nhdsWithin_le_nhds
      exact eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hne j)))
    obtain ⟨δ, ⟨hδs, hδj⟩, hδpos⟩ :=
      (((eventually_sign_change hgt hg't).and hδ2).and self_mem_nhdsWithin).exists
    have hcx : Continuous fun x : Fin n → ℝ =>
        (fib x p).eval (t - δ) * (fib x p).eval (t + δ) :=
      ((continuous_eval_fib p).comp (continuous_const.prodMk continuous_id)).mul
        ((continuous_eval_fib p).comp (continuous_const.prodMk continuous_id))
    have hev1 : ∀ᶠ x in 𝓝 x0, (fib x p).eval (t - δ) * (fib x p).eval (t + δ) < 0 :=
      (hcx.tendsto x0).eventually (eventually_lt_nhds hδs)
    have hev2 : ∀ᶠ x in 𝓝[Z] x0, ∀ j, δ < |ξ j x - t| := by
      refine eventually_all.2 fun j => ?_
      have : Tendsto (fun x => |ξ j x - t|) (𝓝[Z] x0) (𝓝 |extendFrom Z (ξ j) x0 - t|) :=
        ((hlim j).sub_const t).abs
      exact this.eventually (eventually_gt_nhds (hδj j))
    obtain ⟨x, hx1, hx2, hxZ⟩ :=
      ((hev1.filter_mono (nhdsWithin_le_nhds (s := Z))).and
        (hev2.and self_mem_nhdsWithin)).exists
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc (f := fun s => (fib x p).eval s)
      (Polynomial.continuous _).continuousOn (zero_mem_uIcc_of_mul_neg hx1)
    have hsF : (spec x (prodFib Q)).eval s = 0 := eval_spec_prodFib_eq_zero_iff.2 ⟨p, hpQ, hs0⟩
    obtain ⟨i, rfl⟩ := (hroots x hxZ s).1 hsF
    have hδ0 : (0 : ℝ) < δ := hδpos
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact absurd (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (not_le.2 (hx2 i))
  · rintro ⟨j, rfl⟩
    have hT : Tendsto (fun x => (spec x (prodFib Q)).eval (ξ j x)) (𝓝[Z] x0)
        (𝓝 ((spec x0 (prodFib Q)).eval (extendFrom Z (ξ j) x0))) :=
      ((continuous_eval_spec _).tendsto _).comp
        ((hlim j).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
    have hT0 : Tendsto (fun x => (spec x (prodFib Q)).eval (ξ j x)) (𝓝[Z] x0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun x hx => ((hroots x hx _).2 ⟨j, rfl⟩).symm)
    exact eval_spec_prodFib_eq_zero_iff.1 (tendsto_nhds_unique hT hT0)

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
