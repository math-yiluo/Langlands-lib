import Langlands.Analysis.HilbertSchmidtIntegralKernel
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-! # Integrated right translations on a fundamental domain -/

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace Langlands.Analysis

universe u

variable {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]
  {D : Set G}

/-- Choose a measurable representative on a conull union of orbits. On the
remaining orbits the map is constant, so left invariance holds everywhere. -/
private theorem domain_selector (hD : IsFundamentalDomain Γ D μ) :
    ∃ s : G → G, Measurable s ∧ (∀ γ : Γ, ∀ x, s (γ.val * x) = s x) ∧
      (∀ᵐ x ∂μ.restrict D, s x = x) ∧ (∀ᵐ x ∂μ, ∃ γ : Γ, s x = γ.val * x) := by
  classical
  obtain ⟨U, hU, hm, he⟩ := hD.fundamentalInterior.nullMeasurableSet.exists_measurable_subset_ae_eq
  have hUD : U =ᵐ[μ] D := by
    apply he.trans
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hD.measure_fundamentalFrontier] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, fun h' => hx ⟨h, h'⟩⟩⟩
  let P := fun x : G => ∃ γ : Γ, γ.val * x ∈ U
  let s := fun x : G => if h : P x then h.choose.val * x else 1
  have hs (x : G) (γ : Γ) (hγ : γ.val * x ∈ U) : s x = γ.val * x := by
    have h : P x := ⟨γ, hγ⟩
    rw [show s x = _ from dite_eq_left h]
    by_cases e : h.choose * γ⁻¹ = 1
    · rw [mul_inv_eq_one.mp e]
    exfalso
    apply (mem_fundamentalInterior.mp (hU h.choose_spec)).2 _ e
    refine ⟨γ.val * x, (hU hγ).1, ?_⟩
    change (↑(h.choose * γ⁻¹) : G) * (γ.val * x) = _
    simp [mul_assoc]
  have hP : MeasurableSet {x | P x} := by
    simp only [P, ofPred_exists]
    exact MeasurableSet.iUnion fun (γ : Γ) => (measurable_const_mul γ.val) hm
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have h : s ⁻¹' A = (⋃ γ : Γ, (fun x => γ.val * x) ⁻¹' (U ∩ A)) ∪
        ({x | P x}ᶜ ∩ (fun _ : G => (1 : G)) ⁻¹' A) := by
      ext x
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred]
      constructor
      · intro hx
        by_cases hp : P x
        · exact Or.inl ⟨hp.choose, hp.choose_spec, hs x _ hp.choose_spec ▸ hx⟩
        · exact Or.inr ⟨hp, by simpa [s, hp] using hx⟩
      · rintro (⟨γ, hγ, h⟩ | ⟨hp, h⟩)
        · rwa [hs x γ hγ]
        · simpa [s, hp] using h
    rw [h]
    exact (MeasurableSet.iUnion fun (γ : Γ) => (measurable_const_mul γ.val) (hm.inter hA)).union
      (hP.compl.inter (measurable_const hA))
  · intro γ x
    by_cases h : P (γ.val * x)
    · rw [hs _ _ h.choose_spec, hs x (h.choose * γ) (by simpa [mul_assoc] using h.choose_spec)]
      simp [mul_assoc]
    · have hn : ¬ P x := by
        rintro ⟨q, hq⟩
        exact h ⟨q * γ⁻¹, by simpa [mul_assoc] using hq⟩
      simp [s, h, hn]
  · apply (ae_restrict_iff'₀ hD.nullMeasurableSet).mpr
    filter_upwards [hUD] with x hx h
    simpa using hs x 1 (by simpa using (show x ∈ U from hx.symm ▸ h))
  · have h' : ∀ᵐ x ∂μ, ∀ γ : Γ, γ.val * x ∈ U ↔ γ.val * x ∈ D := by
      exact ae_all_iff.mpr fun γ => (measurePreserving_mul_left μ γ.val).quasiMeasurePreserving.ae
        (hUD.mono fun _ h => iff_of_eq h)
    filter_upwards [hD.ae_covers, h'] with x hx h
    obtain ⟨γ, hγ⟩ := hx
    exact ⟨γ, hs x γ ((h γ).mpr hγ)⟩

variable [μ.IsMulRightInvariant]

private theorem domain_preserving (hD : IsFundamentalDomain Γ D μ) (s : G → G)
    (hm : Measurable s) (hi : ∀ γ : Γ, ∀ x, s (γ.val * x) = s x)
    (hs : ∀ᵐ x ∂μ.restrict D, s x = x) (g : G) :
    MeasurePreserving (fun x => s (x * g)) (μ.restrict D) (μ.restrict D) := by
  have hg := measurePreserving_mul_right μ g
  have hD' := hD.preimage_of_equiv hg.quasiMeasurePreserving (Function.bijective_id (α := Γ))
    (fun γ x => mul_assoc γ.val x g)
  have hmg : Measurable (fun x => s (x * g)) := hm.comp hg.measurable
  refine ⟨hmg, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hmg hA, Measure.restrict_apply (hmg hA),
    hD.measure_set_eq hD' (hmg hA) (by
      intro γ
      ext x
      change s (γ.val * x * g) ∈ A ↔ s (x * g) ∈ A
      rw [mul_assoc, hi]), Measure.restrict_apply hA]
  change μ ((fun x => x * g) ⁻¹' (s ⁻¹' A ∩ D)) = _
  rw [hg.measure_preimage ((hm hA).nullMeasurableSet.inter hD.nullMeasurableSet),
    ← Measure.restrict_apply (hm hA), ← Measure.restrict_apply hA]
  exact measure_congr (hs.mono fun x hx => by simp [hx])

private theorem orbit_measurable (m : Measure G) [IsFiniteMeasure m]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 m)] (s : G → G) (hm : Measurable s)
    (π : G →* (Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m))
    (hp : ∀ g, ∀ φ : Lp ℂ 2 m, (π g φ : G → ℂ) =ᵐ[m] fun x => φ (s (x * g)))
    (φ : Lp ℂ 2 m) : StronglyMeasurable (fun g => π g φ) := by
  classical
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 m)
  have : Countable ι := OperatorIdeals.countable_of_hilbertBasis b
  have hc (i : ι) : StronglyMeasurable (fun g => b.repr (π g φ) i) := by
    have he : (fun g => b.repr (π g φ) i) = fun g =>
        ∫ x, inner ℂ (b i x) (φ (s (x * g))) ∂m := by
      funext g
      rw [b.repr_apply_apply, L2.inner_def]
      exact integral_congr_ae ((hp g φ).mono fun x hx => congrArg (inner ℂ (b i x)) hx)
    rw [he]
    exact (((Lp.stronglyMeasurable (b i)).comp_measurable (measurable_snd (α := G))).inner (𝕜 := ℂ)
      ((Lp.stronglyMeasurable φ).comp_measurable (hm.comp
        (measurable_snd.mul measurable_fst)))).integral_prod_right'
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι))
    (f := fun I g => ∑ i ∈ I, b.repr (π g φ) i • b i) ?_
    (tendsto_pi_nhds.mpr fun g => b.hasSum_repr (π g φ))
  exact fun I => I.stronglyMeasurable_fun_sum fun i _ => (hc i).smul_const _


omit [μ.IsMulRightInvariant] in
private theorem domain_unfold (hD : IsFundamentalDomain Γ D μ) (s : G → G)
    (hi : ∀ γ : Γ, ∀ x, s (γ.val * x) = s x) (hs : ∀ᵐ x ∂μ.restrict D, s x = x)
    (φ f : G → ℂ) (x : G) (hf : Integrable (fun g => f g * φ (s (x * g))) μ) :
    (∫ g, f g * φ (s (x * g)) ∂μ) =
      ∫ y in D, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * φ y ∂μ := by
  let H := fun y => f (x⁻¹ * y) * φ (s y)
  have hH : Integrable H μ := by
    simpa only [H, Function.comp_def, mul_inv_cancel_left] using
      hf.comp_mul_left x⁻¹
  have he : (∫ g, f g * φ (s (x * g)) ∂μ) = ∫ y, H y ∂μ := by
    rw [← integral_mul_left_eq_self H x]
    simp only [H, inv_mul_cancel_left]
  have hm (γ : Γ) : AEStronglyMeasurable (fun y => H (γ • y)) (μ.restrict D) :=
    (hH.comp_mul_left γ.val).aestronglyMeasurable.restrict
  have hsum : (∑' γ : Γ, ∫⁻ y in D, ‖H (γ • y)‖ₑ ∂μ) ≠ ⊤ := by
    rw [← hD.lintegral_eq_tsum'' (fun y => ‖H y‖ₑ)]
    exact hH.2.ne
  rw [he, hD.integral_eq_tsum'' H hH, ← integral_tsum hm hsum]
  refine integral_congr_ae ?_
  filter_upwards [hs] with y hy
  rw [← tsum_mul_right]
  refine tsum_congr fun γ => ?_
  change f (x⁻¹ * (γ.val * y)) * φ (s (γ.val * y)) = _
  rw [hi, hy, mul_assoc]

/-- Right translations on the given domain realize all integrable convolution
weights by their periodized kernels, almost everywhere for each vector. -/
theorem exists_domain_action [SigmaFinite μ] [IsFiniteMeasure (μ.restrict D)]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 (μ.restrict D))]
    (hD : IsFundamentalDomain Γ D μ) :
    let m := μ.restrict D
    ∃ (π : G →* (Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m))
      (hn : ∀ g φ, ‖π g φ‖ = ‖φ‖) (hm : ∀ φ, StronglyMeasurable (fun g => π g φ)),
      ∀ (f : G → ℂ) (hf : Integrable f μ) (φ : Lp ℂ 2 m),
      (integratedIsometricAction μ π hn (fun ψ => (hm ψ).aestronglyMeasurable) f hf φ : G → ℂ)
        =ᵐ[m] fun x => ∫ y, (∑' γ : Γ, f (x⁻¹ * γ.val * y)) * φ y ∂m := by
  obtain ⟨s, hm, hi, hs, horb⟩ := domain_selector hD
  let m := μ.restrict D
  let act := fun x g => s (x * g)
  have hp := domain_preserving hD s hm hi hs
  let U := fun g => (Lp.compMeasurePreservingₗᵢ ℂ (fun x => act x g) (hp g) :
    Lp ℂ 2 m →ₗᵢ[ℂ] Lp ℂ 2 m)
  have hu (g : G) (φ : Lp ℂ 2 m) : (U g φ : G → ℂ) =ᵐ[m] fun x => φ (s (x * g)) :=
    Lp.coeFn_compMeasurePreserving φ (hp g)
  let π : G →* (Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) := {
    toFun := fun g => (U g).toContinuousLinearMap
    map_one' := by
      refine ContinuousLinearMap.ext fun φ => Lp.ext ((hu 1 φ).trans ?_)
      filter_upwards [hs] with x hx
      change φ (s (x * 1)) = φ x
      rw [mul_one, hx]
    map_mul' := by
      intro g h
      refine ContinuousLinearMap.ext fun φ => Lp.ext ((hu (g * h) φ).trans
        (Filter.EventuallyEq.trans ?_ (hu g (U h φ)).symm))
      have hr := (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae horb
      filter_upwards [(hp g).quasiMeasurePreserving.ae (hu h φ),
        ae_restrict_of_ae (s := D) hr] with x hx hx'
      obtain ⟨γ, hγ⟩ := hx'
      change (U h φ) (s (x * g)) = φ (s (s (x * g) * h)) at hx
      rw [hx, hγ, mul_assoc, hi, mul_assoc] }
  have hn : ∀ g φ, ‖π g φ‖ = ‖φ‖ := fun g φ => (U g).norm_map φ
  have hsm := orbit_measurable m s hm π hu
  refine ⟨π, hn, hsm, fun f hf φ => ?_⟩
  obtain ⟨hint, hrep⟩ := integratedTranslationPointwise G m G μ act
    (hm.comp (measurable_fst.mul measurable_snd)) hp π hn
    (fun ψ => (hsm ψ).aestronglyMeasurable) hu f hf φ
  exact hrep.trans (hint.mono fun x hx => domain_unfold hD s hi hs φ f x hx)

end Langlands.Analysis
