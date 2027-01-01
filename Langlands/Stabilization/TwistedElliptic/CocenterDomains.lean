import Langlands.Stabilization.TwistedElliptic.CentralFibreIntegral
import Langlands.Global.LeftCosetFundamentalDomain

/-! # Fundamental domains adapted to integration over the kernel -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.CocenterIntegration

open Global Global.WeilSiegel

variable {K B H : Type*} [Group K] [Group B] [Group H]
  (j : K →* B) (p : B →* H) (Δ : Subgroup K) (Γ : Subgroup B) (Λ : Subgroup H)

private theorem domain_in_image (him : Γ.map p = Λ ⊓ p.range)
    (hfac : ∀ h, ∃ b, h * (p b)⁻¹ ∈ Λ) {V : Set H}
    (hV : ∀ h, ∃! m : Γ.map p, (m : H) * h ∈ V) (h : H) :
    ∃! l : Λ, (l : H) * h ∈ V ∩ (p.range : Set H) := by
  obtain ⟨b, hb⟩ := hfac h
  obtain ⟨m, hm, hu⟩ := hV (p b)
  have hm' : (m : H) ∈ Λ ⊓ p.range := him ▸ m.property
  let l : Λ := ⟨m * (h * (p b)⁻¹)⁻¹, Λ.mul_mem hm'.1 (Λ.inv_mem hb)⟩
  have he : (l : H) * h = m * p b := by
    change m * (h * (p b)⁻¹)⁻¹ * h = _
    group
  refine ⟨l, by dsimp only; rw [he]; exact ⟨hm, p.range.mul_mem hm'.2 ⟨b,rfl⟩⟩, ?_⟩
  intro a ha
  have ha' : (a : H) * (h * (p b)⁻¹) ∈ Γ.map p := by
    rw [him]
    refine ⟨Λ.mul_mem a.property hb, ?_⟩
    rw [← mul_assoc]
    exact p.range.mul_mem ha.2 (p.range.inv_mem ⟨b,rfl⟩)
  have ha'' : (a : H) * (h * (p b)⁻¹) = m := congrArg Subtype.val
    (hu ⟨_, ha'⟩ (by
      change (a : H) * (h * (p b)⁻¹) * p b ∈ V
      rw [mul_assoc, inv_mul_cancel_right]
      exact ha.1))
  exact Subtype.ext (eq_mul_inv_of_mul_eq ha'')

private theorem domain_over_image (hex : Δ.map j = Γ ⊓ p.ker)
    {S : Set K} (hS : ∀ k, ∃! d : Δ, (d : K) * k ∈ S)
    {V : Set H} (hV : ∀ h, ∃! m : Γ.map p, (m : H) * h ∈ V)
    (d : B → K) (hd : ∀ k b, d (j k * b) = k * d b) (b : B) :
    ∃! g : Γ, (g : B) * b ∈ p ⁻¹' V ∩ d ⁻¹' S := by
  obtain ⟨⟨m, a, ha, rfl⟩, hm, hu⟩ := hV (p b)
  obtain ⟨k,hk,hu'⟩ := hS (d (a * b))
  have hjk : j k ∈ Γ ⊓ p.ker := by rw [← hex]; exact ⟨k, k.property, rfl⟩
  refine ⟨⟨j k * a, Γ.mul_mem hjk.1 ha⟩, ?_, ?_⟩
  · change p (j k * a * b) ∈ V ∧ d (j k * a * b) ∈ S
    rw [map_mul, map_mul, MonoidHom.mem_ker.mp hjk.2, one_mul, mul_assoc, hd]
    exact ⟨hm, hk⟩
  · intro g hg
    have he : p g = p a := congrArg Subtype.val
      (hu ⟨p g, g, g.property, rfl⟩ (show p g * p b ∈ V by rw [← map_mul]; exact hg.1))
    have hg' : (g : B) * a⁻¹ ∈ Δ.map j := by
      rw [hex]
      exact ⟨Γ.mul_mem g.property (Γ.inv_mem ha), MonoidHom.mem_ker.mpr
        (by rw [map_mul, map_inv, he, mul_inv_cancel])⟩
    obtain ⟨l, hl, hgl⟩ := hg'
    have hg'' : (g : B) = j l * a := (eq_mul_inv_iff_mul_eq.mp hgl).symm
    have hs : d ((g : B) * b) ∈ S := hg.2
    rw [hg'', mul_assoc, hd] at hs
    have e : l = k := congrArg Subtype.val (hu' ⟨l,hl⟩ hs)
    exact Subtype.ext (hg''.trans (by rw [e]))

variable [MeasurableSpace K] [TopologicalSpace K] [T2Space K] [BorelSpace K]
  [SecondCountableTopology K] [SigmaCompactSpace K]
  [MeasurableSpace B] [TopologicalSpace B] [T2Space B] [BorelSpace B]
  [SecondCountableTopology B] [SigmaCompactSpace B] [MeasurableMul₂ B] [MeasurableInv B]
  [MeasurableSpace H] [TopologicalSpace H] [T2Space H] [BorelSpace H]
  [IsTopologicalGroup H] [SecondCountableTopology H]

/-- With exactness on the rational subgroups and the adelic image meeting every
rational orbit, choose measurable domains simultaneously. The target domain lies
in the image, and over it the source domain has the prescribed kernel slices. -/
theorem adapted_domains (hj : Function.Injective j) (hjc : Continuous j) (hp : Continuous p)
    (he : j.range = p.ker) (hex : Δ.map j = Γ ⊓ p.ker)
    (him : Γ.map p = Λ ⊓ p.range) (hfac : ∀ h, ∃ b, h * (p b)⁻¹ ∈ Λ)
    (hΛ : IsDiscrete (Λ : Set H)) {S : Set K} (hSm : MeasurableSet S)
    (hS : ∀ k, ∃! l : Δ, (l : K) * k ∈ S) (μ : Measure B) (ν : Measure H) :
    ∃ (T : Set B) (R : Set H) (c : H → B),
      MeasurableSet T ∧ IsFundamentalDomain Γ T μ ∧
      MeasurableSet R ∧ IsFundamentalDomain Λ R ν ∧ R ⊆ range p ∧
      ∀ h ∈ range p, p (c h) = h ∧ ∀ k, j k * c h ∈ T ↔ h ∈ R ∧ k ∈ S := by
  have hM : IsDiscrete (Γ.map p : Set H) := hΛ.mono (show Γ.map p ≤ Λ by rw [him]; exact inf_le_left)
  obtain ⟨V,hVm,hV⟩ := LeftCosetSpace.exists_measurable_fundamentalDomain (Γ.map p) hM
  let R := V ∩ (p.range : Set H)
  have hpr : MeasurableSet (range p) := by
    rw [show range p = ⋃ n, p '' compactCovering B n by
      rw [← image_iUnion, iUnion_compactCovering, image_univ]]
    exact MeasurableSet.iUnion fun n =>
      ((isCompact_compactCovering B n).image hp).isClosed.measurableSet
  have hRm : MeasurableSet R := hVm.inter hpr
  obtain ⟨c, hc, hpc⟩ := exists_measurable_orbit_section p hp
  obtain ⟨r, hr, hjr⟩ := exists_measurable_orbit_section j hjc
  let d : B → K := fun b => r (b * (c (p b))⁻¹)
  have hdm : Measurable d := hr.comp (measurable_id.mul (hc.comp hp.measurable).inv)
  have hd (b) : j (d b) = b * (c (p b))⁻¹ := by
    apply hjr
    change b * (c (p b))⁻¹ ∈ j.range
    rw [he, MonoidHom.mem_ker, map_mul, map_inv, hpc _ ⟨b,rfl⟩, mul_inv_cancel]
  have hker (k) : p (j k) = 1 := MonoidHom.mem_ker.mp (he ▸ (show j k ∈ j.range from ⟨k,rfl⟩))
  have hmul (k b) : d (j k * b) = k * d b := by
    apply hj
    rw [hd, map_mul j, hd, map_mul, hker, one_mul, mul_assoc]
  let T := p ⁻¹' V ∩ d ⁻¹' S
  have hTm : MeasurableSet T := (hp.measurable hVm).inter (hdm hSm)
  refine ⟨T,R,c,hTm,IsFundamentalDomain.mk' hTm.nullMeasurableSet
    (domain_over_image j p Δ Γ hex hS hV d hmul), hRm,
    IsFundamentalDomain.mk' hRm.nullMeasurableSet (domain_in_image p Γ Λ him hfac hV),
    inter_subset_right, fun h hh => ⟨hpc h hh, fun k => ?_⟩⟩
  change p (j k * c h) ∈ V ∧ d (j k * c h) ∈ S ↔ (h ∈ V ∧ h ∈ range p) ∧ k ∈ S
  have h1 : d (c h) = 1 := hj (by rw [hd, hpc h hh, mul_inv_cancel, map_one])
  rw [map_mul, hker, one_mul, hpc h hh, hmul, h1, mul_one, and_iff_left hh]

variable [MeasurableMul K] (κ : Measure K) (μ : Measure B) (ν : Measure H)
  [SFinite κ] [SFinite μ] [SFinite ν] [κ.IsMulRightInvariant]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

/-- If the kernel has covolume one and the source and target have equal
positive finite strip mass, the fibre integrals have the prescribed scale. -/
theorem integrate_domains (hj : Function.Injective j) (hjc : Continuous j) (hp : Continuous p)
    (he : j.range = p.ker) (hex : Δ.map j = Γ ⊓ p.ker)
    (him : Γ.map p = Λ ⊓ p.range) (hfac : ∀ h, ∃ b, h * (p b)⁻¹ ∈ Λ)
    (hΛ : IsDiscrete (Λ : Set H)) {S : Set K} (hSm : MeasurableSet S)
    (hS : ∀ k, ∃! l : Δ, (l : K) * k ∈ S) (hκ : κ S = 1)
    {W : Set H} (hW : MeasurableSet W) {t : ℝ≥0∞} (h0 : t ≠ 0) (ht : t ≠ ∞)
    (hμ : ∀ T, IsFundamentalDomain Γ T μ → μ (T ∩ p ⁻¹' W) = t)
    (hν : ∀ R, IsFundamentalDomain Λ R ν → ν (R ∩ W) = t)
    (f : B → ℝ≥0∞) (g : H → ℝ≥0∞) (hf : Measurable f)
    (hoff : ∀ h, h ∉ range p → g h = 0)
    (hon : ∀ b, g (p b) = ∫⁻ k, f (j k * b) ∂κ) :
    (∫⁻ h, g h ∂ν) = ∫⁻ b, f b ∂μ := by
  classical
  obtain ⟨T,R,c,hTm,hT,hRm,hR,hsub,hc⟩ :=
    adapted_domains j p Δ Γ Λ hj hjc hp he hex him hfac hΛ hSm hS μ ν
  have hm := hμ T hT
  refine CentralSequence.integral_of_fibre_test j p κ μ ν hjc.measurable hp he
    (hTm.inter (hp.measurable hW)) (hm.symm ▸ h0) (hm.symm ▸ ht) ?_ f g hf hoff hon
  intro a _ ha hb
  have hker (k) : p (j k) = 1 := MonoidHom.mem_ker.mp (he ▸ (show j k ∈ j.range from ⟨k,rfl⟩))
  have heq : a = (R ∩ W).indicator 1 := by
    funext h
    by_cases hh : h ∈ range p
    · obtain ⟨e,hs⟩ := hc h hh
      have he' : (fun k => j k * c h) ⁻¹' (T ∩ p ⁻¹' W) = {k | h ∈ R ∩ W ∧ k ∈ S} := by
        ext k
        change j k * c h ∈ T ∧ p (j k * c h) ∈ W ↔ (h ∈ R ∧ h ∈ W) ∧ k ∈ S
        rw [hs, map_mul, hker, one_mul, e, and_assoc, and_assoc]
        exact and_congr_right' and_comm
      have hv := hb (c h)
      rw [e, he'] at hv
      by_cases hw : h ∈ R ∩ W
      · simpa only [hw, true_and, ofPred_mem_eq, hκ, indicator_of_mem hw, Pi.one_apply] using hv
      · simpa only [hw, false_and, ofPred_false, measure_empty, indicator_of_notMem hw] using hv
    · rw [ha h hh, indicator_of_notMem (fun hs => hh (hsub hs.1))]
  rw [heq, lintegral_indicator_one (hRm.inter hW), hν R hR, hm]

end Langlands.Stabilization.TwistedElliptic.CocenterIntegration
