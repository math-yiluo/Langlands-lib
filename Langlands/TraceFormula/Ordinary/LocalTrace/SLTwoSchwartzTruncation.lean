import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzKernel

/-! # The constant term of the SL₂ kernel on pairs of Cartan Schwartz tests -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "S" => π.GroupSchwartz ζ × π.GroupSchwartz ζ
local notation "ν" => dg.map (QuotientGroup.mk (s := Subgroup.center G))

/-- Constant coefficient expressed by the elliptic term and the two absolutely
convergent split integrals at the lattice scale of `π`. -/
def schwartzConstant (f : S) : ℂ := integratedConstant dg dt dq π.step f.1 f.2

include ht in
theorem continuous_ellipticTerm : Continuous (fun f : S => ellipticTerm F dg f.1 f.2) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have h := π.continuousDensity_elliptic (ζ := ζ) dg dt ht
  apply h.continuous_integral.congr
  intro f
  rw [integral_prod _ (h.integrable f), ellipticTerm]
  simp only [ellipticDensity, integral_const_mul]

include ht hw in
theorem continuous_schwartzConstant : Continuous (π.schwartzConstant (ζ := ζ) dg dt dq) :=
  (π.continuous_ellipticTerm dg dt ht).add (continuous_const.mul
    ((π.continuousDensity_split dg dt ht dq hw π.step_pos).continuous_integral.sub
      (π.continuousDensity_volume dg dt ht dq hw π.step_pos).continuous_integral))

include ht hw in
/-- Finite-parameter Weyl unfolding on the central Schwartz space. -/
theorem truncatedKernel_eq_unfolded (f : S) (T : lattice F)
    (hs : Integrable (fun z => splitDensity f.1 f.2 z * orbitalCutoff dt T z.2)
      (dt.prod (dq.prod dq))) :
    truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T =
      unfoldedGeometric dg dt dq f.1 f.2 T := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hi := π.integrable_groupDensity dg f T
  have hi' : Integrable (fun z : G × G => ellipticDensity f.1 f.2 z *
      (SLTwo.truncationData F).truncation T z.2) ((dg.restrict (ellipticSet F)).prod dg) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hi.restrict
  refine (π.truncatedKernel_eq_groupTruncation dg f T).trans ?_
  refine (weylIntegral dg dt dq ht hw (truncatedConjugacy dg f.1 f.2 T) hi.integral_prod_left).trans ?_
  rw [unfoldedGeometric, splitTruncation_eq_weyl dg dt dq hw f.1 (π.continuous_groupSchwartz f.2) T hs,
    ellipticTruncation, integral_prod _ hi']
  rfl

include ht hw in
/-- One continuous coefficient works for every positive regularity parameter. -/
theorem schwartz_hasConstantTerm (f : S) {δ : ℝ} (hδ : 0 < δ) :
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T)
      (π.schwartzConstant dg dt dq f) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hf := (π.continuousDensity_split dg dt ht dq hw π.step_pos).integrable f
  have hv := (π.continuousDensity_volume dg dt ht dq hw π.step_pos).integrable f
  obtain ⟨hi, hs⟩ := orbitalCutoff_hasConstantTerm dt ht π.step_pos π.generates
    (p := fun z : diagonal F × Q × Q => z.2) continuous_snd hf hv (δ := 1) one_pos (by norm_num)
  have he := (π.continuousDensity_elliptic dg dt ht).integrable f
  have hc : HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (ellipticTruncation dg f.1 f.2) (ellipticTerm F dg f.1 f.2) := by
    refine ⟨affineWeight _ 0 (ellipticTerm F dg f.1 f.2), ?_, affineWeight_constantTerm ..⟩
    simpa only [affineWeight_eval, zero_mul, zero_add, sub_self] using
      (ellipticTruncation_tendsto dg f.1 f.2 he 1).2.sub_const (ellipticTerm F dg f.1 f.2)
  obtain ⟨E, hE, heq⟩ := hc.add (hs.smul (1 / 2))
  have hunfold : (fun T : lattice F => truncatedKernel ν ν (SLTwo.truncationData F) f.1 f.2 T) =
      unfoldedGeometric dg dt dq f.1 f.2 :=
    funext fun T => π.truncatedKernel_eq_unfolded dg dt ht dq hw f T (hi T)
  rw [hunfold]
  exact ⟨E, hE.mono_left (regionFilter_le_one _ hδ), heq⟩

variable (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))

include ht hw hU in
theorem localDistribution_eq (f : S) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    localDistribution ν ν (SLTwo.truncationData F) (lattice F) root δ f.1 f.2 =
      π.schwartzConstant dg dt dq f := by
  apply localDistribution_eq_of_hasConstantTerm
  · rw [regionFilter_eq_one _ hδ hδ']; exact hU
  exact π.schwartz_hasConstantTerm dg dt ht dq hw f hδ

include ht hw hU in
theorem schwartzConstant_eq_geometricSide (f : S) :
    π.schwartzConstant dg dt dq f = geometricSide F dg dt dq f.1 f.2 := by
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hf := (π.continuousDensity_split dg dt ht dq hw π.step_pos).integrable f
  have hv := (π.continuousDensity_volume dg dt ht dq hw π.step_pos).integrable f
  rw [schwartzConstant, integratedConstant, geometricSide,
    (integral_splitDensity_sub dt dq π.step_pos π.generates hU f.1 f.2 hf hv).2]

include ht hw hU in
theorem geometricExpansion (f : S) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    localDistribution ν ν (SLTwo.truncationData F) (lattice F) root δ f.1 f.2 =
      geometricSide F dg dt dq f.1 f.2 :=
  (π.localDistribution_eq dg dt ht dq hw hU f hδ hδ').trans
    (π.schwartzConstant_eq_geometricSide dg dt ht dq hw hU f)

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
