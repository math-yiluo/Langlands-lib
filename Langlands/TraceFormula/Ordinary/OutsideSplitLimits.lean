import Langlands.TraceFormula.Ordinary.OutsideSplitIntegral
import Langlands.TraceFormula.Ordinary.RegularTwists

/-! # Simultaneous Levi limits of the outside normalizing family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open MeasureTheory
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {R P : Finset E}
  {D D' : P → Weight U} {f g : E → PartialL}

/-- On the joint regular set, the limits of the two-sided chamber ratios at every Levi
are the values of the same continued outside coefficient on the projected parameters. -/
theorem chamber_hasLimits (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (hf : Products D p f) (hg : Products D' p g)
    (ho : ∀ β : P, ∀ v ∉ V, (block (D β) p v).Opposite (block (D' β) p v))
    (hk : ∀ β : P, (D' β).scale = -(D β).scale)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (jointDomain f g) L) :
    HasLimits (subsystem R L) a (Chamber.halfShift a (P ∩ subsystem R L) f g x)
      (values a (r R a D p hp) x) := by
  have h : PairedProducts (V : Set (FinitePlace F))ᶜ (blocks D p) (blocks D' p) P f g := by
    intro β hβ
    refine ⟨hf.product hβ, hg.product hβ, fun v hv => ?_, ?_⟩
    · rw [blocks_of_mem v hβ, blocks_of_mem v hβ]
      exact ho _ v hv
    · exact (hg ⟨β, hβ⟩).1.trans ((hk _).trans (congrArg Neg.neg (hf ⟨β, hβ⟩).1.symm))
  rw [Chamber.halfShift_eq]
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  have hsub : subsystem R L = subsystem R (centralSpace (subsystem R L)) := by rw [hz]
  have hp' : P ∩ subsystem R L ∈ parabolics (subsystem R L) a := by
    obtain ⟨y, hy⟩ := exists_regular_point R L
    rw [subsystem_eq hR hy]
    exact inter_leviRoots_mem_parabolics hP
  have hx' := regular_coordinate hP ((mem_leviSpaces_iff hR ha L).mp hL).1 hx
  have hn := (regular_paired f g).normalized hp' hx'
  intro M hM y hy
  obtain ⟨hm, hlm⟩ := subsystem_levi hR ha hL hM
  have eq := (h.extends_paired hR ha hP (hp.choose_spec.1.growth hf hp.choose_spec.2) M hm).2
    (regularSet_project hlm hx)
  unfold values
  rw [r_eq hR ha hP hp hm hf, ← eq]
  exact family_limits hS ha' hsub hn M hM y hy

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideEstimate OutsideSplitting

variable {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K)
  {V : Finset (FinitePlace K)} (h : ramified χ ⊆ V) {L : Submodule ℝ ℝ}

theorem outsideAt_eq_normalizing (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) (x : ℝ) :
    outsideAt χ V x L = values axis (normalizingCoefficient χ h) x L := by
  rw [outsideAt_values χ h, values, Satake.determinants_eq root_set axis_levi upper_chamber
    rootScale_pos (axis_order χ h) (axisTest_star _) (unitary χ h hu) _ _ _ hL,
    distinct_normalizing χ h hL, values]

include h in
theorem normalizing_hasLimits (hu : χ.IsUnitary) {x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)}
    (hx : x ∈ regularSet roots axis (jointDomain (lowerL χ V) (upperL χ V)) ⊥) :
    HasLimits roots axis (normalizingFamily χ V x) (outsideAt χ V x) := by
  have hs : subsystem roots ⊥ = roots := by
    refine Finset.filter_true_of_mem fun β _ => ?_
    exact Subsingleton.elim _ _
  have ht := Satake.chamber_hasLimits root_set axis_levi upper_chamber (lower_order χ h) ambient
    (lower_products χ h) (upper_products χ h)
    (fun _ _ hv => (opposite χ (1 / 2) (by norm_num) hu h hv).symm)
    (fun β => (neg_neg (upperWeight K β).scale).symm) hx
  rw [hs, Finset.inter_eq_left.mpr (show chamber ⊆ roots from fun _ hb =>
    (chamber_root upper_chamber hb).1), ← normalizingFamily_eq] at ht
  intro M hM y hy
  rw [outsideAt_eq_normalizing χ h hu hM]
  exact ht M hM y hy

include h in
theorem ae_normalizing_hasLimits (hu : χ.IsUnitary)
    (ν : Measure ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) [ν.IsAddHaarMeasure] :
    ∀ᵐ x ∂ν, HasLimits roots axis (normalizingFamily χ V x.val) (outsideAt χ V x.val) := by
  filter_upwards [ChamberSplitting.ae_regularSet roots axis ⊥ (lowerL χ V) ν,
    ChamberSplitting.ae_regularSet roots axis ⊥ (upperL χ V) ν] with x hx hy
  exact normalizing_hasLimits χ h hu (x := x) fun α hα hn hmem =>
    ⟨hx α hα hn hmem, hy α hα hn hmem⟩

/-- The coefficient of a fixed Levi as a function of the ambient twist. -/
def axisCoefficient (V : Finset (FinitePlace K)) (L : Submodule ℝ ℝ)
    (x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ)) : ℂ := outsideAt χ V x.val L

/-- Estimate on the entire twist axis, including the constant self term. -/
theorem outsideAt_axis_estimate (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (axisCoefficient χ V L) := by
  unfold axisCoefficient
  rcases eq_bot_or_eq_top L with rfl | rfl
  · exact outsideAt_estimate χ hu ambient
  by_cases hv : ramified χ ⊆ V
  · change AnalyticEstimate (fun x : ↥(axis ⊓ (⊥ : Submodule ℝ ℝ)ᗮ) => outsideAt χ V x.val axis)
    simp only [outsideAt_eq_normalizing χ hv hu hL, values, normalizing_self, Pi.one_apply]
    exact AnalyticEstimate.of_polynomial (C := 1) (d := 0) analyticOnNhd_const (by simp)
  · simp only [outsideAt, dite_eq_right hv, Pi.zero_apply]
    exact AnalyticEstimate.zero

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
