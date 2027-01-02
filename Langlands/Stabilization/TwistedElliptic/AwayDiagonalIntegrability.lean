import Batteries.Tactic.OpenPrivate
import Langlands.Stabilization.TwistedElliptic.TamagawaKernelReductionProof
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Integrability of all diagonals associated with an away factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open Global AdelicGroupPoints GroupScheme Analysis Analysis.OperatorIdeals
open HarmonicAnalysis (SchwartzBruhat)
open private separable_domain from Langlands.Stabilization.TwistedElliptic.TamagawaKernelReductionProof

universe u

variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]

private theorem coset_expansion (b : SchwartzBruhat L) :
    ∃ (K : OpenSubgroup L) (_ : IsCompact (K : Set L)) (s : Finset (L ⧸ K.toSubgroup)),
      ∀ l, b l = ∑ q ∈ s, b q.out * (K : Set L).indicator (fun _ => (1 : ℂ)) (q.out⁻¹ * l) := by
  classical
  obtain ⟨K, -, hK, h⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance L {b} ⊤
  have hr := (h b (by simp)).2
  let Q := L ⧸ K.toSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology K.isOpen
  have hs : (QuotientGroup.mk '' tsupport (b : L → ℂ) : Set Q).Finite :=
    (b.hasCompactSupport.isCompact.image (QuotientGroup.continuous_mk)).finite_of_discrete
  refine ⟨K, hK, hs.toFinset, fun l => ?_⟩
  let a : Q := QuotientGroup.mk l
  rw [Finset.sum_eq_single a]
  · have hmem : a.out⁻¹ * l ∈ (K : Set L) := QuotientGroup.eq.mp (QuotientGroup.out_eq' a)
    rw [Set.indicator_of_mem hmem, mul_one]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup l
    change b l = b (QuotientGroup.mk l : L ⧸ K.toSubgroup).out
    rw [hk, hr k l]
  · intro q _ hq
    have hn : q.out⁻¹ * l ∉ (K : Set L) := fun hl => hq
      ((QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr hl))
    rw [Set.indicator_of_notMem hn, mul_zero]
  · intro ha
    have hz : b a.out = 0 := by
      by_contra h'
      exact ha (hs.mem_toFinset.mpr ⟨a.out, subset_tsupport _ h', QuotientGroup.out_eq' a⟩)
    rw [hz, zero_mul]

section Translation

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

private theorem integrated_translate_sum (m : Measure G) [m.IsHaarMeasure]
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) m)
    {ι : Type u} (s : Finset ι) (c : ι → ℂ) (j : ι → G)
    (f h : G → ℂ) (hf : Integrable f m) (hh : Integrable h m)
    (he : ∀ g, f g = ∑ q ∈ s, c q * h ((j q)⁻¹ * g)) :
    integratedIsometricAction m π hn hm f hf =
      (∑ q ∈ s, c q • π (j q)).comp (integratedIsometricAction m π hn hm h hh) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hi (q : ι) : Integrable (fun g => h ((j q)⁻¹ * g) • π g x) m :=
    isometricActionIntegrand_integrable m π hn hm _ (hh.comp_mul_left (j q)⁻¹) x
  simp only [integratedIsometricAction_apply, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply]
  simp_rw [he, Finset.sum_smul, mul_smul]
  rw [integral_finsetSum s (f := fun q g => c q • h ((j q)⁻¹ * g) • π g x)
    (fun q _ => (hi q).smul (c q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_smul, ← (π (j q)).integral_comp_comm
    (isometricActionIntegrand_integrable m π hn hm _ hh x),
    ← integral_mul_left_eq_self (fun g => h ((j q)⁻¹ * g) • π g x) (j q)]
  simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]

end Translation

open scoped CategoryTheory.MonObj
open Adelic

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}

set_option maxHeartbeats 600000 in
/-- Pointwise summability of the diagonal and integrability on the fundamental domain,
for an arbitrary locally constant test of compact support at the selected place. -/
theorem GaugeLevel.integrable_awayDiagonal (a : GaugeLevel A d) (hA : IsSemisimple A)
    (D : Set (AdelicGroupPoints F A))
    (hD : IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val))
    (p : AdelicGroupPoints F A →ₜ* L) (j : L →ₜ* AdelicGroupPoints F A)
    (hj : ∀ l, p (j l) = l) (w : AdelicGroupPoints F A → ℂ) (hw : a.IsAwayFactor D p j w)
    (b : SchwartzBruhat L) :
    let f := fun g => (w g * b (p g)).re
    (∀ x : AdelicGroupPoints F A, Summable (fun q : rationalSubgroup F A => f (x⁻¹ * q.val * x))) ∧
      IntegrableOn (traceRemainder (F := F) (A := A) f) D (a.m.map Subtype.val) := by
  have := a.reductive.isAffineHom
  have := a.reductive.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := AdelicGroupPoints.secondCountableTopology F A
  have := a.strip.1
  have : SigmaFinite (a.m.map Subtype.val) :=
    SigmaFinite.of_isFiniteMeasureOnCompacts _
  have := Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (modularCharacter_eq_one_of_isConnectedReductive F A a.reductive) (a.m.map Subtype.val)
  let dm := (a.m.map Subtype.val).restrict D
  have hmass : dm.real Set.univ = a.t := by
    rw [Measure.real, Measure.restrict_apply_univ, a.strip_eq_of_semisimple hA hD]
  have : IsFiniteMeasure dm := by
    exact ⟨lt_top_iff_ne_top.mpr (fun ht => by
      have hp := a.strip.2.1
      rw [← hmass, Measure.real, ht, ENNReal.toReal_top] at hp
      exact (lt_irrefl _ hp))⟩
  have := separable_domain dm
  obtain ⟨π, hn, hm, hrep⟩ := Analysis.exists_domain_action hD
  let g := fun b : SchwartzBruhat L =>
    (⟨⟨fun x => w x * b (p x), hw.1.mul (b.locallyConstant.continuous.comp p.continuous)⟩,
      hw.2.2.2.1 b⟩ : C_c(AdelicGroupPoints F A, ℂ))
  have hi (t : SchwartzBruhat L) : Integrable (g t) (a.m.map Subtype.val) :=
    (g t).continuous.integrable_of_hasCompactSupport (g t).hasCompactSupport
  let T := fun t => integratedIsometricAction (a.m.map Subtype.val) π hn
    (fun ψ => (hm ψ).aestronglyMeasurable) (g t) (hi t)
  obtain ⟨K, hK, s, hb⟩ := coset_expansion b
  let u := Hecke.TestFunction.characteristic K.isClopen hK
  have htu : IsTraceClass (T u) := hw.2.2.2.2 K hK _ (hrep _ (hi u))
  have htb : IsTraceClass (T b) := by
    have he (x : AdelicGroupPoints F A) : g b x = ∑ q ∈ s, b q.out * g u ((j q.out)⁻¹ * x) := by
      change w x * b (p x) = ∑ q ∈ s, b q.out * (w ((j q.out)⁻¹ * x) * u (p ((j q.out)⁻¹ * x)))
      rw [hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, map_inv, hj, ← map_inv j, (hw.2.2.1 _ _).1, mul_left_comm]
      rfl
    unfold T
    rw [integrated_translate_sum _ π hn _ s (fun q => b q.out) (fun q => j q.out)
      (g b) (g u) (hi b) (hi u) he]
    exact isTraceClass_postcomp _ _ htu
  obtain ⟨v, hv, hvint, -⟩ :=
    real_diagonal_of_kernel (rationalSubgroup F A) dm (g b) (T b) htb (hrep _ (hi b))
  refine ⟨fun x => (hv x).summable, ?_⟩
  change Integrable (traceRemainder (F := F) (A := A) (fun x => (g b x).re)) dm
  have hr : traceRemainder (F := F) (A := A) (fun x => (g b x).re) =
      fun x => v x - (g b 1).re := by
    funext x
    rw [traceRemainder, (hv x).tsum_eq]
  rw [hr]
  exact hvint.sub (integrable_const _)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
